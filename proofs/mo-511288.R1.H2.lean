import OMAReductions.R_mo_511288_R1
import Mathlib

namespace OMA.P_mo_511288_H2

open Finset MvPolynomial OMA.S_mo_511288

private lemma row_antitone {n : ℕ} (p : Nat.Partition n) : Antitone (row p) := by
  intro i j hij
  unfold row
  set L := p.parts.sort (· ≥ ·)
  have hpw : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  by_cases hj : j < L.length
  · have hi : i < L.length := lt_of_le_of_lt hij hj
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt
  · simp only [List.getElem?_eq_none (not_lt.mp hj), Option.getD_none]
    exact Nat.zero_le _

private lemma row_le_n {n : ℕ} (p : Nat.Partition n) (i : ℕ) : row p i ≤ n := by
  unfold row
  set L := p.parts.sort (· ≥ ·)
  by_cases hi : i < L.length
  · simp only [List.getElem?_eq_getElem hi, Option.getD_some]
    have hmem : L[i] ∈ p.parts := by
      have : L[i] ∈ (L : Multiset ℕ) := Multiset.mem_coe.mpr (List.getElem_mem hi)
      rwa [Multiset.sort_eq] at this
    calc L[i] ≤ p.parts.sum := Multiset.le_sum_of_mem hmem
      _ = n := p.parts_sum
  · simp [List.getElem?_eq_none (not_lt.mp hi)]

private lemma col_le_n {n : ℕ} (p : Nat.Partition n) (j : ℕ) : col p j ≤ n := by
  unfold col
  have h1 : (p.parts.filter fun r => j < r).card ≤ p.parts.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  have h2 : p.parts.card ≤ p.parts.sum := by
    have hpos : ∀ r ∈ p.parts, 1 ≤ r := fun r hr => p.parts_pos hr
    have := Multiset.card_nsmul_le_sum hpos
    simpa using this
  have hsum := p.parts_sum
  omega

private lemma j_lt_row_iff_i_lt_col {n : ℕ} (p : Nat.Partition n) (i j : ℕ) :
    j < row p i ↔ i < col p j := by
  unfold row col
  set L := p.parts.sort (· ≥ ·)
  have hpw : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hcard : (p.parts.filter fun r => j < r).card = (L.filter fun r => decide (j < r)).length := by
    have hcoe : (L : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≥ ·)
    rw [← hcoe]
    simp
  rw [hcard]
  have hfilt : ∀ M : List ℕ, (M.filter fun r => decide (j < r)).length =
      ((Finset.range M.length).filter (fun k => j < M[k]?.getD 0)).card := by
    intro M
    induction M with
    | nil => simp
    | cons a l ih =>
      rw [List.filter_cons]
      have hshift : ((Finset.range (l.length + 1)).filter fun k => j < (a :: l)[k]?.getD 0) =
          (if j < a then {0} else ∅) ∪
          ((Finset.range l.length).filter fun k => j < l[k]?.getD 0).image Nat.succ := by
        ext k
        cases k with
        | zero =>
          simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and,
            List.getElem?_cons_zero, Option.getD_some, Finset.mem_union, Finset.mem_image,
            Nat.succ_ne_zero, and_false, exists_false, or_false]
          split_ifs with h <;> simp [h]
        | succ k =>
          simp only [Finset.mem_filter, Finset.mem_range, Nat.succ_lt_succ_iff,
            List.getElem?_cons_succ, Finset.mem_union, Finset.mem_image, Nat.succ.injEq,
            exists_eq_right]
          split_ifs <;> simp
      rw [List.length_cons, hshift, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Nat.succ_injective,
        ← ih]
      · by_cases hja : j < a <;> simp [hja, Nat.add_comm]
      · split_ifs <;> simp
  rw [hfilt L]
  have hmono : ∀ (k₁ k₂ : ℕ), k₁ ≤ k₂ → j < L[k₂]?.getD 0 → j < L[k₁]?.getD 0 := by
    intro k₁ k₂ hle h2
    exact lt_of_lt_of_le h2 (row_antitone p hle)
  have hset : ((Finset.range L.length).filter fun k => j < L[k]?.getD 0) =
      Finset.range ((Finset.range L.length).filter fun k => j < L[k]?.getD 0).card := by
    set S := (Finset.range L.length).filter fun k => j < L[k]?.getD 0
    have hdown : ∀ a b, a < b → b ∈ S → a ∈ S := by
      intro a b hab hb
      simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
      exact ⟨lt_trans hab hb.1, hmono a b hab.le hb.2⟩
    have hsub : (∀ a b, a < b → b ∈ S → a ∈ S) → S = Finset.range S.card := by
      intro hd
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_range]
        have hlt : Finset.range (x + 1) ⊆ S := by
          intro y hy
          rw [Finset.mem_range] at hy
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hy) with rfl | hlt
          · exact hx
          · exact hd y x hlt hx
        have hc := Finset.card_le_card hlt
        rw [Finset.card_range] at hc
        omega
      · simp
    exact hsub hdown
  constructor
  · intro hi
    have hlen : i < L.length := by
      by_contra h
      simp [List.getElem?_eq_none (not_lt.mp h)] at hi
    have hmem : i ∈ (Finset.range L.length).filter fun k => j < L[k]?.getD 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen, hi⟩
    rw [hset, Finset.mem_range] at hmem
    exact hmem
  · intro hi
    rw [← Finset.mem_range, ← hset, Finset.mem_filter] at hi
    exact hi.2

private def betaVal {n : ℕ} (p : Nat.Partition n) (i : Fin n) : Fin (2 * n) :=
  ⟨row p i.val + (n - 1 - i.val), by have := row_le_n p i.val; omega⟩

private def gammaVal {n : ℕ} (p : Nat.Partition n) (j : Fin n) : Fin (2 * n) :=
  ⟨n - col p j.val + j.val, by have := col_le_n p j.val; omega⟩

private lemma betaVal_strictAnti {n : ℕ} (p : Nat.Partition n) : StrictAnti (betaVal p) := by
  intro i j hij
  show (betaVal p j).val < (betaVal p i).val
  dsimp [betaVal]
  have h := row_antitone p hij.le
  omega

private lemma gammaVal_strictMono {n : ℕ} (p : Nat.Partition n) : StrictMono (gammaVal p) := by
  intro i j hij
  show (gammaVal p i).val < (gammaVal p j).val
  dsimp [gammaVal]
  have hcol : col p j.val ≤ col p i.val := by
    unfold col
    apply Multiset.card_le_card
    rw [Multiset.le_iff_count]
    intro r
    simp only [Multiset.count_filter]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (lt_trans hij h1)
    · exact Nat.zero_le _
    · exact le_rfl
  have hci := col_le_n p i.val
  have hcj := col_le_n p j.val
  omega

private lemma gammaVal_lt_betaVal_iff {n : ℕ} (p : Nat.Partition n) (i j : Fin n) :
    gammaVal p j < betaVal p i ↔ j.val < row p i.val := by
  have hiff := j_lt_row_iff_i_lt_col p i.val j.val
  have hcj := col_le_n p j.val
  show (gammaVal p j).val < (betaVal p i).val ↔ j.val < row p i.val
  dsimp [gammaVal, betaVal]
  omega

private lemma betaVal_ne_gammaVal {n : ℕ} (p : Nat.Partition n) (i j : Fin n) :
    betaVal p i ≠ gammaVal p j := by
  have hiff := j_lt_row_iff_i_lt_col p i.val j.val
  have hcj := col_le_n p j.val
  intro h
  have hv := congrArg Fin.val h
  dsimp [betaVal, gammaVal] at hv
  omega

private lemma betaVal_sub_gammaVal {n : ℕ} (p : Nat.Partition n) {i j : Fin n}
    (hj : j.val < row p i.val) :
    (betaVal p i).val - (gammaVal p j).val =
      (row p i.val - (j.val + 1)) + (col p j.val - (i.val + 1)) + 1 := by
  have hi : i.val < col p j.val := (j_lt_row_iff_i_lt_col p i.val j.val).mp hj
  have hcj := col_le_n p j.val
  dsimp [betaVal, gammaVal]
  omega

private def betaSet {n : ℕ} (p : Nat.Partition n) : Finset (Fin (2 * n)) :=
  Finset.univ.image (betaVal p)

private def gammaSet {n : ℕ} (p : Nat.Partition n) : Finset (Fin (2 * n)) :=
  Finset.univ.image (gammaVal p)

private lemma card_betaSet {n : ℕ} (p : Nat.Partition n) : (betaSet p).card = n := by
  rw [betaSet, Finset.card_image_of_injective _ (betaVal_strictAnti p).injective,
    Finset.card_univ, Fintype.card_fin]

private lemma gammaSet_eq_compl_betaSet {n : ℕ} (p : Nat.Partition n) :
    gammaSet p = (betaSet p)ᶜ := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_compl]
    intro hb
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨i, _, hi⟩
    exact betaVal_ne_gammaVal p i j hi
  · rw [Finset.card_compl, card_betaSet, Fintype.card_fin, gammaSet,
      Finset.card_image_of_injective _ (gammaVal_strictMono p).injective,
      Finset.card_univ, Fintype.card_fin]
    omega

private lemma hookCount_eq_beta_gamma {n : ℕ} (p : Nat.Partition n) (t : ℕ) :
    hookCount p t =
      ∑ b ∈ betaSet p, ((gammaSet p).filter fun g => g < b ∧ t ∣ (b.val - g.val)).card := by
  unfold hookCount
  rw [betaSet, Finset.sum_image (fun a _ b _ h => (betaVal_strictAnti p).injective h)]
  refine Finset.sum_bij (fun i hi => ⟨i, Finset.mem_range.mp hi⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
  · intro fi _; exact ⟨fi.val, Finset.mem_range.mpr fi.isLt, Fin.eta fi _⟩
  · intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    let fi : Fin n := ⟨i, hi'⟩
    have hcard : ((Finset.range (row p i)).filter fun j =>
        t ∣ (row p i - (j + 1)) + (col p j - (i + 1)) + 1).card =
        ((Finset.univ : Finset (Fin n)).filter fun j : Fin n =>
          j.val < row p fi.val ∧ t ∣ ((betaVal p fi).val - (gammaVal p j).val)).card := by
      refine Finset.card_bij (fun j hj => ⟨j, lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) (row_le_n p i)⟩) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hj.1, ?_⟩
        rw [betaVal_sub_gammaVal p hj.1]
        exact hj.2
      · intro j₁ _ j₂ _ h
        exact congrArg Fin.val h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨j.val, ?_, Fin.eta j _⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨hj.1, ?_⟩
        rw [← betaVal_sub_gammaVal p hj.1]
        exact hj.2
    rw [hcard, gammaSet]
    refine Finset.card_bij (fun j _ => gammaVal p j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨j, rfl⟩, (gammaVal_lt_betaVal_iff p fi j).mpr hj.1, hj.2⟩
    · intro j₁ _ j₂ _ h
      exact (gammaVal_strictMono p).injective h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hg
      rcases hg.1 with ⟨j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(gammaVal_lt_betaVal_iff p fi j).mp hg.2.1, hg.2.2⟩

private lemma count_lt_dvd_fin {N : ℕ} (b : Fin N) {t : ℕ} (ht : 0 < t) :
    ((Finset.univ : Finset (Fin N)).filter fun g : Fin N => g < b ∧ t ∣ (b.val - g.val)).card =
      b.val / t := by
  have h : ((Finset.univ : Finset (Fin N)).filter fun g : Fin N => g < b ∧ t ∣ (b.val - g.val)).card =
      (Finset.range (b.val / t)).card := by
    refine Finset.card_bij (fun g hg => g.val / t) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      rw [Finset.mem_range]
      obtain ⟨k, hk⟩ := hg.2
      have hgb : g.val < b.val := hg.1
      have hkpos : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        subst this
        omega
      have hdiv : b.val = g.val + t * k := by omega
      have : b.val / t = g.val / t + k := by
        rw [hdiv, Nat.add_mul_div_left _ _ ht]
      omega
    · intro g₁ hg₁ g₂ hg₂ hdiv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
      obtain ⟨k₁, hk₁⟩ := hg₁.2
      obtain ⟨k₂, hk₂⟩ := hg₂.2
      have h1 : g₁.val < b.val := hg₁.1
      have h2 : g₂.val < b.val := hg₂.1
      have hm1 : g₁.val % t = b.val % t := by
        have : b.val = g₁.val + t * k₁ := by omega
        rw [this, Nat.add_mul_mod_self_left]
      have hm2 : g₂.val % t = b.val % t := by
        have : b.val = g₂.val + t * k₂ := by omega
        rw [this, Nat.add_mul_mod_self_left]
      apply Fin.ext
      have e1 := Nat.div_add_mod g₁.val t
      have e2 := Nat.div_add_mod g₂.val t
      rw [hdiv] at e1
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      have hlt : m * t + b.val % t < b.val := by
        have hdm := Nat.div_add_mod b.val t
        have hle : (m + 1) * t ≤ (b.val / t) * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hm)
        nlinarith
      refine ⟨⟨m * t + b.val % t, lt_trans hlt b.isLt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hlt, ?_⟩
        refine ⟨b.val / t - m, ?_⟩
        have e := Nat.div_add_mod b.val t
        have hmul : t * (b.val / t - m) = t * (b.val / t) - t * m := Nat.mul_sub_left_distrib t (b.val / t) m
        rw [hmul]
        have : m * t = t * m := Nat.mul_comm m t
        omega
      · dsimp only
        rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt (Nat.mod_lt b.val ht), add_zero]
  rw [h, Finset.card_range]

private lemma sum_filter_lt_eq_choose {α : Type*} [LinearOrder α] (S : Finset α) :
    2 * ∑ b ∈ S, (S.filter fun a => a < b).card = S.card * (S.card - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hsplit : ∑ b ∈ insert x s, ((insert x s).filter fun a => a < b).card =
        (s.filter fun a => a < x).card +
        ∑ b ∈ s, ((s.filter fun a => a < b).card + if x < b then 1 else 0) := by
      rw [Finset.sum_insert hx]
      congr 1
      · congr 1
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | ha, hlt⟩
          · exact absurd hlt (lt_irrefl _)
          · exact ⟨ha, hlt⟩
        · rintro ⟨ha, hlt⟩
          exact ⟨Or.inr ha, hlt⟩
      · apply Finset.sum_congr rfl
        intro b hb
        by_cases hxb : x < b
        · rw [if_pos hxb, ← Finset.card_insert_of_notMem (by simp only [Finset.mem_filter]; exact fun h => hx h.1)]
          congr 1
          ext a
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | ha, hlt⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨ha, hlt⟩
          · rintro (rfl | ⟨ha, hlt⟩)
            · exact ⟨Or.inl rfl, hxb⟩
            · exact ⟨Or.inr ha, hlt⟩
        · rw [if_neg hxb, add_zero]
          congr 1
          ext a
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | ha, hlt⟩
            · exact absurd hlt hxb
            · exact ⟨ha, hlt⟩
          · rintro ⟨ha, hlt⟩
            exact ⟨Or.inr ha, hlt⟩
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_boole]
    simp only [Nat.cast_id]
    have hpart : (s.filter fun a => a < x).card + (s.filter fun b => x < b).card = s.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext a
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
        · intro ha
          rcases lt_trichotomy a x with h | rfl | h
          · exact Or.inl ⟨ha, h⟩
          · exact absurd ha hx
          · exact Or.inr ⟨ha, h⟩
      · rw [Finset.disjoint_left]
        intro a h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact absurd (lt_trans h1.2 h2.2) (lt_irrefl _)
    rw [Finset.card_insert_of_notMem hx]
    simp only [Nat.add_sub_cancel]
    have hmul : (s.card + 1) * s.card = s.card * (s.card - 1) + 2 * s.card := by
      cases hc : s.card with
      | zero => simp
      | succ k => simp; ring
    omega

private lemma hookCount_bound {n : ℕ} (p : Nat.Partition n) {t : ℕ} (ht : 0 < t)
    (α : Fin n → ℕ) (hαinj : Function.Injective α)
    (hαle : ∀ i, α i ≤ (betaVal p i).val)
    (hαdvd : ∀ i, t ∣ ((betaVal p i).val - α i)) :
    (∑ i : Fin n, ((betaVal p i).val - α i)) ≤ t * hookCount p t := by
  have hmod : ∀ i : Fin n, α i % t = (betaVal p i).val % t := by
    intro i
    obtain ⟨k, hk⟩ := hαdvd i
    have := hαle i
    have he : (betaVal p i).val = α i + t * k := by omega
    rw [he, Nat.add_mul_mod_self_left]
  have hdiff : ∀ i : Fin n, (betaVal p i).val - α i = t * ((betaVal p i).val / t - α i / t) := by
    intro i
    obtain ⟨k, hk⟩ := hαdvd i
    have := hαle i
    have he : (betaVal p i).val = α i + t * k := by omega
    have hdiv : (betaVal p i).val / t = α i / t + k := by
      rw [he, Nat.add_mul_div_left _ _ ht]
    rw [hdiv, Nat.add_sub_cancel_left]
    omega
  have hsum_diff : ∑ i : Fin n, ((betaVal p i).val - α i) =
      t * ∑ i : Fin n, ((betaVal p i).val / t - α i / t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hdiff i
  rw [hsum_diff]
  apply Nat.mul_le_mul_left
  have hdiv_le : ∀ i : Fin n, α i / t ≤ (betaVal p i).val / t := fun i =>
    Nat.div_le_div_right (hαle i)
  have hhc : hookCount p t =
      ∑ b ∈ betaSet p, (b.val / t - ((betaSet p).filter fun a => a < b ∧ t ∣ (b.val - a.val)).card) := by
    rw [hookCount_eq_beta_gamma p t, gammaSet_eq_compl_betaSet p]
    apply Finset.sum_congr rfl
    intro b _
    have htot := count_lt_dvd_fin b ht
    have hpart : ((betaSet p).filter fun g => g < b ∧ t ∣ (b.val - g.val)).card +
        (((betaSet p)ᶜ).filter fun g => g < b ∧ t ∣ (b.val - g.val)).card =
        ((Finset.univ : Finset (Fin (2 * n))).filter fun g => g < b ∧ t ∣ (b.val - g.val)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext g; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]
        intro g h1 h2
        simp only [Finset.mem_filter, Finset.mem_compl] at h1 h2
        exact h2.1 h1.1
    omega
  have hsum_le_sub : ∀ (A B : Fin n → ℕ), (∀ i, A i ≤ B i) →
      ∑ i : Fin n, (B i - A i) + ∑ i : Fin n, A i = ∑ i : Fin n, B i := by
    intro A B hAB
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hAB i)
  have h1 := hsum_le_sub (fun i => α i / t) (fun i => (betaVal p i).val / t) hdiv_le
  have h2 : ∑ b ∈ betaSet p, (b.val / t - ((betaSet p).filter fun a => a < b ∧ t ∣ (b.val - a.val)).card) +
      ∑ b ∈ betaSet p, ((betaSet p).filter fun a => a < b ∧ t ∣ (b.val - a.val)).card =
      ∑ b ∈ betaSet p, b.val / t := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    apply Nat.sub_add_cancel
    rw [← count_lt_dvd_fin b ht]
    apply Finset.card_le_card
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hg.2
  have hbeta_sum : ∑ b ∈ betaSet p, b.val / t = ∑ i : Fin n, (betaVal p i).val / t := by
    rw [betaSet, Finset.sum_image (fun a _ b _ h => (betaVal_strictAnti p).injective h)]
  rw [hhc]
  suffices hcmp : ∑ b ∈ betaSet p, ((betaSet p).filter fun a => a < b ∧ t ∣ (b.val - a.val)).card ≤
      ∑ i : Fin n, α i / t by
    omega
  have hfiber_lhs : ∑ b ∈ betaSet p, ((betaSet p).filter fun a => a < b ∧ t ∣ (b.val - a.val)).card =
      ∑ r ∈ Finset.range t,
        ∑ b ∈ (betaSet p).filter (fun b => b.val % t = r),
          (((betaSet p).filter (fun a => a.val % t = r)).filter fun a => a < b).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun b : Fin (2 * n) => b.val % t)
      (fun b _ => Finset.mem_range.mpr (Nat.mod_lt b.val ht))]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro b hb
    have hbr : b.val % t = r := (Finset.mem_filter.mp hb).2
    congr 1
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha, hab, hdvd⟩
      obtain ⟨k, hk⟩ := hdvd
      have : a.val < b.val := hab
      have he : b.val = a.val + t * k := by omega
      have ham : a.val % t = r := by
        rw [← hbr, he, Nat.add_mul_mod_self_left]
      exact ⟨⟨ha, ham⟩, hab⟩
    · rintro ⟨⟨ha, ham⟩, hab⟩
      refine ⟨ha, hab, ?_⟩
      have : a.val < b.val := hab
      have e1 := Nat.div_add_mod b.val t
      have e2 := Nat.div_add_mod a.val t
      refine ⟨b.val / t - a.val / t, ?_⟩
      have hmul : t * (b.val / t - a.val / t) = t * (b.val / t) - t * (a.val / t) :=
        Nat.mul_sub_left_distrib t (b.val / t) (a.val / t)
      rw [hmul]
      omega
  have hfiber_rhs : ∑ i : Fin n, α i / t =
      ∑ r ∈ Finset.range t, ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => (betaVal p i).val % t = r), α i / t := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin n => (betaVal p i).val % t)
      (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ ht))]
  rw [hfiber_lhs, hfiber_rhs]
  apply Finset.sum_le_sum
  intro r _
  set Sr := (betaSet p).filter (fun b => b.val % t = r)
  set Ir := (Finset.univ : Finset (Fin n)).filter (fun i => (betaVal p i).val % t = r)
  have hcard_eq : Sr.card = Ir.card := by
    symm
    refine Finset.card_bij (fun i _ => betaVal p i) ?_ ?_ ?_
    · intro i hi
      simp only [Ir, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Sr, betaSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨i, rfl⟩, hi⟩
    · intro i₁ _ i₂ _ h
      exact (betaVal_strictAnti p).injective h
    · intro b hb
      simp only [Sr, betaSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hb
      rcases hb.1 with ⟨i, rfl⟩
      exact ⟨i, by simp [Ir, hb.2], rfl⟩
  have hdiv_inj : Set.InjOn (fun i : Fin n => α i / t) (Ir : Set (Fin n)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 : α i₁ % t = r := by rw [hmod i₁]; exact (Finset.mem_filter.mp hi₁).2
    have h2 : α i₂ % t = r := by rw [hmod i₂]; exact (Finset.mem_filter.mp hi₂).2
    apply hαinj
    have e1 := Nat.div_add_mod (α i₁) t
    have e2 := Nat.div_add_mod (α i₂) t
    dsimp only at heq
    rw [heq] at e1
    omega
  have hsum_img : ∑ i ∈ Ir, α i / t = ∑ x ∈ Ir.image (fun i => α i / t), x := by
    rw [Finset.sum_image (fun a ha b hb h => hdiv_inj ha hb h)]
  have hlow : ∀ (T : Finset ℕ), T.card * (T.card - 1) ≤ 2 * ∑ x ∈ T, x := by
    intro T
    have hbij : 2 * ∑ x ∈ T, x ≥ 2 * ∑ y ∈ Finset.range T.card, y := by
      set horder := T.orderEmbOfFin rfl
      have hsumT : ∑ x ∈ T, x = ∑ k : Fin T.card, horder k := by
        symm
        refine Finset.sum_bij (fun k _ => horder k) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.orderEmbOfFin_mem T rfl k
        · intro k₁ _ k₂ _ h; exact horder.injective h
        · intro x hx
          have hmem : x ∈ Set.range horder := by rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨k, rfl⟩ := hmem
          exact ⟨k, Finset.mem_univ k, rfl⟩
        · intro _ _; rfl
      have hsumR : ∑ y ∈ Finset.range T.card, y = ∑ k : Fin T.card, k.val := by
        rw [← Fin.sum_univ_eq_sum_range (fun y => y)]
      have hge : ∀ (m : ℕ) (k : Fin T.card), k.val = m → m ≤ horder k := by
        intro m
        induction m with
        | zero => intro _ _; exact Nat.zero_le _
        | succ m ih =>
          intro k hk
          let k' : Fin T.card := ⟨m, by omega⟩
          have hlt : horder k' < horder k := horder.strictMono (show k'.val < k.val by dsimp [k']; omega)
          have ih' := ih k' rfl
          omega
      rw [hsumT, hsumR]
      apply Nat.mul_le_mul_left
      exact Finset.sum_le_sum fun k _ => hge k.val k rfl
    have htri : ∀ m : ℕ, 2 * ∑ y ∈ Finset.range m, y = m * (m - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        cases k with
        | zero => simp
        | succ m =>
          have : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
          simp only [Nat.add_sub_cancel] at ih ⊢
          omega
    have htriT := htri T.card
    omega
  have hch := sum_filter_lt_eq_choose Sr
  have hcard_img : (Ir.image fun i => α i / t).card = Sr.card := by
    rw [Finset.card_image_of_injOn hdiv_inj, hcard_eq]
  have hlow' := hlow (Ir.image fun i => α i / t)
  rw [hcard_img, ← hsum_img] at hlow'
  omega

private noncomputable def deltaPoly (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (X i - X j)

private noncomputable def pSum (n k : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ i : Fin n, X i ^ k

private def IsAlt {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), rename σ P = (Equiv.Perm.sign σ : ℤ) • P

private lemma deltaPoly_eq_vandermonde (n : ℕ) :
    deltaPoly n = (Matrix.vandermonde (fun i : Fin n => (X (Fin.rev i) : MvPolynomial (Fin n) ℤ))).det := by
  rw [Matrix.det_vandermonde]
  unfold deltaPoly
  have h1 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X (Fin.rev j) - X (Fin.rev i) : MvPolynomial (Fin n) ℤ)) =
      ∏ p ∈ ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p : Fin n × Fin n => p.1 < p.2),
        (X (Fin.rev p.2) - X (Fin.rev p.1) : MvPolynomial (Fin n) ℤ) := by
    rw [Finset.prod_filter, Finset.prod_product]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_filter]
    congr 1; ext j; simp
  have h2 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (X i - X j : MvPolynomial (Fin n) ℤ)) =
      ∏ p ∈ ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p : Fin n × Fin n => p.1 < p.2),
        (X p.1 - X p.2 : MvPolynomial (Fin n) ℤ) := by
    rw [Finset.prod_filter, Finset.prod_product]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_filter]
  rw [h1, h2]
  refine Finset.prod_bij (fun p _ => (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext h.2 h.1
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hq
    refine ⟨(Fin.rev q.2, Fin.rev q.1), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
    exact Fin.rev_lt_rev.mpr hq
  · intro p _
    simp

private lemma deltaPoly_eq_sum_monomial (n : ℕ) :
    deltaPoly n =
      ∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign τ : ℤ) •
          monomial (Finsupp.equivFunOnFinite.symm (fun k : Fin n => n - 1 - (τ k).val)) (1 : ℤ) := by
  rw [deltaPoly_eq_vandermonde, Matrix.det_apply]
  refine Fintype.sum_equiv
    ((Equiv.mulLeft Fin.revPerm).trans (Equiv.mulRight Fin.revPerm) |>.trans (Equiv.inv (Equiv.Perm (Fin n))))
    _ _ ?_
  intro σ
  set τ₀ : Equiv.Perm (Fin n) := (Fin.revPerm * σ * Fin.revPerm)⁻¹
  have hsign : Equiv.Perm.sign τ₀ = Equiv.Perm.sign σ := by
    dsimp [τ₀]
    rw [Equiv.Perm.sign_inv, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign Fin.revPerm) with h | h <;> rw [h] <;> simp
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, Equiv.inv_apply,
    Matrix.vandermonde_apply]
  change (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (X (Fin.rev (σ i)) : MvPolynomial (Fin n) ℤ) ^ i.val =
    (Equiv.Perm.sign τ₀ : ℤ) •
      monomial (Finsupp.equivFunOnFinite.symm (fun k : Fin n => n - 1 - (τ₀ k).val)) (1 : ℤ)
  rw [hsign]
  congr 1
  have hprod : ∏ i : Fin n, (X (Fin.rev (σ i)) : MvPolynomial (Fin n) ℤ) ^ i.val =
      ∏ k : Fin n, (X k : MvPolynomial (Fin n) ℤ) ^ (n - 1 - (τ₀ k).val) := by
    refine Fintype.prod_equiv (Fin.revPerm * σ) _ _ ?_
    intro i
    set π : Equiv.Perm (Fin n) := Fin.revPerm * σ
    have hval : (τ₀ (π i)).val = n - 1 - i.val := by
      have hmul : τ₀ (π i) = Fin.rev i := by
        have h1 : τ₀ = Fin.revPerm⁻¹ * π⁻¹ := by
          dsimp [τ₀, π]; rw [mul_inv_rev]
        have hpi : π⁻¹ (π i) = i := by
          rw [Equiv.Perm.inv_def]; exact π.symm_apply_apply i
        have hrev_inv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ i = Fin.rev i := by
          rw [Equiv.Perm.inv_eq_iff_eq, Fin.revPerm_apply, Fin.rev_rev]
        rw [h1, Equiv.Perm.mul_apply, hpi, hrev_inv]
      rw [hmul, Fin.val_rev]
      omega
    have hsub : n - 1 - (n - 1 - i.val) = i.val := by omega
    change (X (Fin.rev (σ i)) : MvPolynomial (Fin n) ℤ) ^ i.val =
      (X (π i) : MvPolynomial (Fin n) ℤ) ^ (n - 1 - (τ₀ (π i)).val)
    have hπ : π i = Fin.rev (σ i) := by simp [π, Equiv.Perm.mul_apply, Fin.revPerm_apply]
    rw [hval, hsub, hπ]
  rw [hprod]
  have hmon : ∀ f : Fin n → ℕ,
      ∏ k : Fin n, (X k : MvPolynomial (Fin n) ℤ) ^ f k =
        monomial (Finsupp.equivFunOnFinite.symm f) (1 : ℤ) := by
    intro f
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  exact hmon _

private lemma isAlt_deltaPoly (n : ℕ) : IsAlt (deltaPoly n) := by
  intro σ
  rw [deltaPoly_eq_sum_monomial, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ ?_
  intro τ
  simp only [map_zsmul, rename_monomial]
  rw [Equiv.coe_mulRight, smul_smul]
  have hsign : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign (τ * σ⁻¹) : ℤ) = (Equiv.Perm.sign τ : ℤ) := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [hsign]
  apply congrArg ((Equiv.Perm.sign τ : ℤ) • ·)
  apply congrArg (fun f => monomial f (1 : ℤ))
  ext k
  rw [show (σ : Fin n → Fin n) = (σ : Equiv.Perm (Fin n)) from rfl, Finsupp.mapDomain_equiv_apply]
  rfl

private lemma rename_pSum {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    rename σ (pSum n k) = pSum n k := by
  unfold pSum
  rw [map_sum]
  refine Fintype.sum_equiv σ _ _ ?_
  intro i
  simp

private lemma isAlt_mul_pSum {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsAlt P) (k : ℕ) :
    IsAlt (P * pSum n k) := by
  intro σ
  rw [map_mul, hP σ, rename_pSum, smul_mul_assoc]

private lemma isAlt_mul_prod_pSum {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsAlt P)
    (M : Multiset ℕ) : IsAlt (P * (M.map (pSum n)).prod) := by
  induction M using Multiset.induction_on generalizing P with
  | empty => simpa using hP
  | cons k M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ← mul_assoc]
    exact ih (isAlt_mul_pSum hP k)

private lemma isAlt_coeff_comp {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsAlt P)
    (σ : Equiv.Perm (Fin n)) (e : Fin n →₀ ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm (fun k => e (σ k))) P =
      (Equiv.Perm.sign σ : ℤ) * coeff e P := by
  have hmap : Finsupp.mapDomain ((σ⁻¹ : Equiv.Perm (Fin n)) : Fin n → Fin n) e =
      Finsupp.equivFunOnFinite.symm (fun k => e (σ k)) := by
    ext k
    rw [Finsupp.mapDomain_equiv_apply]
    change e (((σ⁻¹ : Equiv.Perm (Fin n))⁻¹) k) = e (σ k)
    rw [inv_inv]
  have h1 := MvPolynomial.coeff_rename_mapDomain (f := ((σ⁻¹ : Equiv.Perm (Fin n)) : Fin n → Fin n)) σ⁻¹.injective P e
  rw [hmap, hP σ⁻¹, coeff_smul, Equiv.Perm.sign_inv, zsmul_eq_mul] at h1
  change (Equiv.Perm.sign σ : ℤ) * coeff (Finsupp.equivFunOnFinite.symm (fun k => e (σ k))) P = coeff e P at h1
  have hsq : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc coeff (Finsupp.equivFunOnFinite.symm (fun k => e (σ k))) P
      = 1 * coeff (Finsupp.equivFunOnFinite.symm (fun k => e (σ k))) P := (one_mul _).symm
    _ = ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ)) *
          coeff (Finsupp.equivFunOnFinite.symm (fun k => e (σ k))) P := by rw [hsq]
    _ = (Equiv.Perm.sign σ : ℤ) *
          ((Equiv.Perm.sign σ : ℤ) * coeff (Finsupp.equivFunOnFinite.symm (fun k => e (σ k))) P) := by
        rw [mul_assoc]
    _ = (Equiv.Perm.sign σ : ℤ) * coeff e P := by rw [h1]

private lemma isAlt_coeff_eq_zero_of_eq {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsAlt P)
    {e : Fin n →₀ ℕ} {i j : Fin n} (hij : i ≠ j) (he : e i = e j) : coeff e P = 0 := by
  have h := isAlt_coeff_comp hP (Equiv.swap i j) e
  have heq : Finsupp.equivFunOnFinite.symm (fun k => e (Equiv.swap i j k)) = e := by
    ext k
    change e (Equiv.swap i j k) = e k
    by_cases hki : k = i
    · subst hki; simp [he]
    · by_cases hkj : k = j
      · subst hkj; simp [he]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [heq, Equiv.Perm.sign_swap hij] at h
  have hv : ((-1 : ℤˣ) : ℤ) = -1 := rfl
  rw [hv, neg_mul, one_mul] at h
  omega

private lemma isAlt_inj_of_coeff_ne_zero {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsAlt P)
    {e : Fin n →₀ ℕ} (hc : coeff e P ≠ 0) : Function.Injective (fun i : Fin n => e i) := by
  intro i j he
  by_contra hij
  exact hc (isAlt_coeff_eq_zero_of_eq hP hij he)

private lemma coeff_pSum_ne_zero {n k : ℕ} {a : Fin n →₀ ℕ} (ha : coeff a (pSum n k) ≠ 0) :
    ∃ i : Fin n, a = Finsupp.single i k := by
  unfold pSum at ha
  rw [coeff_sum] at ha
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  refine ⟨i, ?_⟩
  have hpow : (X i : MvPolynomial (Fin n) ℤ) ^ k = monomial (Finsupp.single i k) (1 : ℤ) := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hpow, coeff_monomial] at hi
  by_contra hne
  exact hi (if_neg (Ne.symm hne))

private lemma coeff_prod_pSum_ne_zero {n t : ℕ} {M : Multiset ℕ} (hM : ∀ k ∈ M, t ∣ k)
    {γ : Fin n →₀ ℕ} (hγ : coeff γ ((M.map (pSum n)).prod) ≠ 0) :
    (∀ i : Fin n, t ∣ γ i) ∧ (∑ i : Fin n, γ i) = M.sum := by
  induction M using Multiset.induction_on generalizing γ with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one] at hγ
    have h0 : γ = 0 := by
      by_contra hne
      exact hγ (if_neg (Ne.symm hne))
    subst h0
    simp
  | cons k M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, MvPolynomial.coeff_mul] at hγ
    obtain ⟨⟨a, b⟩, hab, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    have hab' : a + b = γ := HasAntidiagonal.mem_antidiagonal.mp hab
    have ha : coeff a (pSum n k) ≠ 0 := left_ne_zero_of_mul hnz
    have hb : coeff b ((M.map (pSum n)).prod) ≠ 0 := right_ne_zero_of_mul hnz
    obtain ⟨i₀, rfl⟩ := coeff_pSum_ne_zero ha
    have hk : t ∣ k := hM k (Multiset.mem_cons_self k M)
    have hM' : ∀ m ∈ M, t ∣ m := fun m hm => hM m (Multiset.mem_cons_of_mem hm)
    obtain ⟨hbdvd, hbsum⟩ := ih hM' hb
    rw [← hab']
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Finsupp.add_apply]
      apply dvd_add
      · by_cases hi : i = i₀
        · subst hi; simp [hk]
        · rw [Finsupp.single_eq_of_ne hi]; exact dvd_zero t
      · exact hbdvd i
    · simp only [Finsupp.add_apply, Finset.sum_add_distrib, Multiset.sum_cons]
      rw [hbsum]
      congr 1
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        exact Finsupp.single_eq_of_ne hi
      · intro h
        exact absurd (Finset.mem_univ i₀) h

private noncomputable def betaExp {n : ℕ} (p : Nat.Partition n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin n => (betaVal p i).val)

private lemma chi_eq_coeff {n : ℕ} (p q : Nat.Partition n) :
    chi p q = coeff (betaExp p) (deltaPoly n * (q.parts.map (pSum n)).prod) := by
  rfl

private lemma stanley_imp_chi_eq_zero {n : ℕ} (p q : Nat.Partition n) (hs : stanley p q) :
    chi p q = 0 := by
  obtain ⟨t, ht, hlt⟩ := hs
  by_contra hne
  rw [chi_eq_coeff] at hne
  set q_ndiv := q.parts.filter (fun k => ¬ t ∣ k)
  set q_div := q.parts.filter (fun k => t ∣ k)
  have hsplit : q.parts = q_ndiv + q_div := by
    have h := Multiset.filter_add_not (fun k => t ∣ k) q.parts
    rw [add_comm] at h
    exact h.symm
  have hprod : deltaPoly n * (q.parts.map (pSum n)).prod =
      (deltaPoly n * (q_ndiv.map (pSum n)).prod) * (q_div.map (pSum n)).prod := by
    rw [hsplit, Multiset.map_add, Multiset.prod_add, mul_assoc]
  rw [hprod, MvPolynomial.coeff_mul] at hne
  obtain ⟨⟨α, γ⟩, hαγ, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hsum : α + γ = betaExp p := HasAntidiagonal.mem_antidiagonal.mp hαγ
  have hα : coeff α (deltaPoly n * (q_ndiv.map (pSum n)).prod) ≠ 0 := left_ne_zero_of_mul hnz
  have hγ : coeff γ ((q_div.map (pSum n)).prod) ≠ 0 := right_ne_zero_of_mul hnz
  have halt : IsAlt (deltaPoly n * (q_ndiv.map (pSum n)).prod) :=
    isAlt_mul_prod_pSum (isAlt_deltaPoly n) q_ndiv
  have hαinj : Function.Injective (fun i : Fin n => α i) := isAlt_inj_of_coeff_ne_zero halt hα
  have hqdiv : ∀ k ∈ q_div, t ∣ k := fun k hk => (Multiset.mem_filter.mp hk).2
  obtain ⟨hγdvd, hγsum⟩ := coeff_prod_pSum_ne_zero hqdiv hγ
  have hαle : ∀ i : Fin n, α i ≤ (betaVal p i).val := by
    intro i
    have hi : α i + γ i = (betaVal p i).val := by
      have := congrArg (fun f : Fin n →₀ ℕ => f i) hsum
      simpa [betaExp] using this
    omega
  have hsub : ∀ i : Fin n, (betaVal p i).val - α i = γ i := by
    intro i
    have hi : α i + γ i = (betaVal p i).val := by
      have := congrArg (fun f : Fin n →₀ ℕ => f i) hsum
      simpa [betaExp] using this
    omega
  have hαdvd : ∀ i : Fin n, t ∣ ((betaVal p i).val - α i) := by
    intro i
    rw [hsub i]
    exact hγdvd i
  have hbound := hookCount_bound p ht (fun i => α i) hαinj hαle hαdvd
  have heqsum : (∑ i : Fin n, ((betaVal p i).val - α i)) = q_div.sum := by
    rw [← hγsum]
    exact Finset.sum_congr rfl fun i _ => hsub i
  rw [heqsum] at hbound
  omega

private noncomputable def descExp {n : ℕ} (S : Finset (Fin (2 * n))) (hS : S.card = n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin n => ((S.orderEmbOfFin hS) (Fin.rev i)).val)

private noncomputable def evalState {n : ℕ} (P : MvPolynomial (Fin n) ℤ)
    (S : Finset (Fin (2 * n))) : ℤ :=
  if h : S.card = n then coeff (descExp S h) P else 0

private def baseSet (n : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun x : Fin (2 * n) => x.val < n)

private def dualSet {n : ℕ} (S : Finset (Fin (2 * n))) : Finset (Fin (2 * n)) :=
  Sᶜ.image Fin.rev

private lemma mem_dualSet {n : ℕ} {S : Finset (Fin (2 * n))} {x : Fin (2 * n)} :
    x ∈ dualSet S ↔ Fin.rev x ∉ S := by
  unfold dualSet
  simp only [Finset.mem_image, Finset.mem_compl]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨Fin.rev x, hx, Fin.rev_rev x⟩

private lemma dualSet_dualSet {n : ℕ} (S : Finset (Fin (2 * n))) :
    dualSet (dualSet S) = S := by
  ext x
  simp [mem_dualSet]

private lemma card_dualSet {n : ℕ} (S : Finset (Fin (2 * n))) :
    (dualSet S).card = 2 * n - S.card := by
  unfold dualSet
  rw [Finset.card_image_of_injective _ Fin.rev_injective, Finset.card_compl, Fintype.card_fin]

private lemma dualSet_baseSet (n : ℕ) : dualSet (baseSet n) = baseSet n := by
  ext x
  rw [mem_dualSet]
  simp only [baseSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
  omega

private lemma card_baseSet (n : ℕ) : (baseSet n).card = n := by
  have hbij : (baseSet n).card = (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    · intro i _
      refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp [baseSet]
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma orderEmbOfFin_eq_of_strictMono {α : Type*} [LinearOrder α] {n : ℕ}
    {S : Finset α} (hS : S.card = n) (f : Fin n ↪o α) (hrange : Set.range f = (S : Set α)) :
    S.orderEmbOfFin hS = f := by
  ext i
  exact (Finset.orderEmbOfFin_unique hS (fun j => by
    have : f j ∈ Set.range f := ⟨j, rfl⟩
    rw [hrange] at this
    exact this) f.strictMono).symm ▸ rfl

private lemma evalState_deltaPoly {n : ℕ} (S : Finset (Fin (2 * n))) :
    evalState (deltaPoly n) S = if S = baseSet n then 1 else 0 := by
  unfold evalState
  by_cases hEq : S = baseSet n
  · subst hEq
    rw [if_pos rfl, dif_pos (card_baseSet n)]
    let f : Fin n ↪o Fin (2 * n) :=
      OrderEmbedding.ofStrictMono (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (2 * n)))
        (fun i j hij => hij)
    have hf_app : ∀ k : Fin n, f k = ⟨k.val, by omega⟩ := fun _ => rfl
    have hrange : Set.range f = (baseSet n : Set (Fin (2 * n))) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe, baseSet, Finset.mem_filter, Finset.mem_univ,
        true_and, hf_app]
      constructor
      · rintro ⟨i, rfl⟩; exact i.isLt
      · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    have hemb : (baseSet n).orderEmbOfFin (card_baseSet n) = f :=
      orderEmbOfFin_eq_of_strictMono (card_baseSet n) f hrange
    have hdesc : descExp (baseSet n) (card_baseSet n) =
        Finsupp.equivFunOnFinite.symm (fun k : Fin n => n - 1 - k.val) := by
      ext k
      change ((baseSet n).orderEmbOfFin (card_baseSet n) (Fin.rev k)).val = n - 1 - k.val
      rw [hemb]
      show (Fin.rev k).val = n - 1 - k.val
      rw [Fin.val_rev]
      omega
    rw [hdesc, deltaPoly_eq_sum_monomial, coeff_sum]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · rw [coeff_smul, coeff_monomial, if_pos (by ext k; simp)]
      simp
    · intro τ _ hτ
      rw [coeff_smul, coeff_monomial]
      split_ifs with he
      · exfalso
        apply hτ
        ext k
        have hk : n - 1 - (τ k).val = n - 1 - k.val := congrArg (fun g : Fin n →₀ ℕ => g k) he
        have h1 : (τ k).val < n := (τ k).isLt
        have h2 : k.val < n := k.isLt
        show (τ k).val = k.val
        omega
      · rw [smul_zero]
    · intro h
      exact absurd (Finset.mem_univ (1 : Equiv.Perm (Fin n))) h
  · rw [if_neg hEq]
    split_ifs with hS
    · have hex : ∃ x ∈ S, n ≤ x.val := by
        by_contra hall
        push Not at hall
        apply hEq
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp [baseSet, hall x hx]
        · rw [card_baseSet, hS]
      obtain ⟨x, hxS, hxn⟩ := hex
      have hmem : x ∈ Set.range (S.orderEmbOfFin hS) := by
        rw [Finset.range_orderEmbOfFin]
        exact hxS
      obtain ⟨j, hj⟩ := hmem
      rw [deltaPoly_eq_sum_monomial, coeff_sum]
      apply Finset.sum_eq_zero
      intro τ _
      rw [coeff_smul, coeff_monomial]
      split_ifs with he
      · exfalso
        have hk : n - 1 - (τ (Fin.rev j)).val = (S.orderEmbOfFin hS (Fin.rev (Fin.rev j))).val :=
          congrArg (fun g : Fin n →₀ ℕ => g (Fin.rev j)) he
        rw [Fin.rev_rev, hj] at hk
        have hlt : (τ (Fin.rev j)).val < n := (τ (Fin.rev j)).isLt
        omega
      · rw [smul_zero]
    · rfl

private lemma evalState_deltaPoly_dual {n : ℕ} (S : Finset (Fin (2 * n))) :
    evalState (deltaPoly n) (dualSet S) = evalState (deltaPoly n) S := by
  rw [evalState_deltaPoly, evalState_deltaPoly]
  have hiff : dualSet S = baseSet n ↔ S = baseSet n := by
    constructor
    · intro h
      have := congrArg dualSet h
      rwa [dualSet_dualSet, dualSet_baseSet] at this
    · intro h
      rw [h, dualSet_baseSet]
  by_cases h : S = baseSet n
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

private lemma coeff_mul_X_pow {n k : ℕ} (P : MvPolynomial (Fin n) ℤ) (i : Fin n) (e : Fin n →₀ ℕ) :
    coeff e (P * X i ^ k) = if k ≤ e i then coeff (e - Finsupp.single i k) P else 0 := by
  have hpow : (X i : MvPolynomial (Fin n) ℤ) ^ k = monomial (Finsupp.single i k) (1 : ℤ) :=
    MvPolynomial.X_pow_eq_monomial
  rw [hpow, MvPolynomial.coeff_mul]
  split_ifs with hk
  · rw [Finset.sum_eq_single (e - Finsupp.single i k, Finsupp.single i k)]
    · simp
    · intro ⟨a, b⟩ hab hne
      rw [coeff_monomial]
      split_ifs with hb
      · exfalso
        apply hne
        subst hb
        have hadd : a + Finsupp.single i k = e := HasAntidiagonal.mem_antidiagonal.mp hab
        ext j
        · have hj := congrArg (fun f : Fin n →₀ ℕ => f j) hadd
          simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hj ⊢
          omega
        · rfl
      · simp
    · intro hnot
      exfalso
      apply hnot
      rw [HasAntidiagonal.mem_antidiagonal]
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hj : j = i
      · subst hj; simp [hk]
      · rw [Finsupp.single_eq_of_ne hj]; simp
  · apply Finset.sum_eq_zero
    intro ⟨a, b⟩ hab
    rw [coeff_monomial]
    split_ifs with hb
    · exfalso
      subst hb
      have hadd := congrArg (fun f : Fin n →₀ ℕ => f i) (HasAntidiagonal.mem_antidiagonal.mp hab)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hadd
      omega
    · simp

private def swapChain (n i : ℕ) : (d : ℕ) → i + d < n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | d + 1, h => swapChain n i d (by omega) * Equiv.swap ⟨i + d, by omega⟩ ⟨i + d + 1, h⟩

private lemma sign_swapChain (n i d : ℕ) (h : i + d < n) :
    (Equiv.Perm.sign (swapChain n i d h) : ℤ) = (-1 : ℤ) ^ d := by
  induction d with
  | zero => simp [swapChain]
  | succ d ih =>
    simp only [swapChain, Equiv.Perm.sign_mul, Units.val_mul]
    have hne : (⟨i + d, by omega⟩ : Fin n) ≠ ⟨i + d + 1, h⟩ := by
      intro heq
      simp only [Fin.mk.injEq] at heq
      omega
    rw [Equiv.Perm.sign_swap hne, ih (by omega)]
    simp [pow_succ]

private lemma swapChain_apply (n i d : ℕ) (h : i + d < n) (j : Fin n) :
    (swapChain n i d h j).val =
      if j.val < i then j.val
      else if j.val < i + d then j.val + 1
      else if j.val = i + d then i
      else j.val := by
  induction d generalizing j with
  | zero =>
    simp only [swapChain, Equiv.Perm.one_apply, add_zero]
    split_ifs <;> omega
  | succ d ih =>
    simp only [swapChain, Equiv.Perm.mul_apply]
    set a : Fin n := ⟨i + d, by omega⟩
    set b : Fin n := ⟨i + d + 1, h⟩
    by_cases h1 : j.val < i
    · have hja : j ≠ a := by intro he; have := congrArg Fin.val he; dsimp [a] at this; omega
      have hjb : j ≠ b := by intro he; have := congrArg Fin.val he; dsimp [b] at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hja hjb, ih (by omega) j]
      simp [h1]
    · by_cases h2 : j.val < i + d
      · have hja : j ≠ a := by intro he; have := congrArg Fin.val he; dsimp [a] at this; omega
        have hjb : j ≠ b := by intro he; have := congrArg Fin.val he; dsimp [b] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hja hjb, ih (by omega) j]
        have hlt : j.val < i + (d + 1) := by omega
        simp [h1, h2, hlt]
      · by_cases h3 : j.val = i + d
        · have hja : j = a := Fin.ext h3
          rw [hja, Equiv.swap_apply_left, ih (by omega) b]
          have hb1 : ¬ b.val < i := by dsimp [b]; omega
          have hb2 : ¬ b.val < i + d := by dsimp [b]; omega
          have hb3 : b.val ≠ i + d := by dsimp [b]; omega
          have ha1 : ¬ a.val < i := by dsimp [a]; omega
          have ha2 : a.val < i + (d + 1) := by dsimp [a]; omega
          rw [if_neg hb1, if_neg hb2, if_neg hb3, if_neg ha1, if_pos ha2]
        · by_cases h4 : j.val = i + d + 1
          · have hjb : j = b := Fin.ext h4
            rw [hjb, Equiv.swap_apply_right, ih (by omega) a]
            have ha1 : ¬ a.val < i := by dsimp [a]; omega
            have ha2 : ¬ a.val < i + d := by dsimp [a]; omega
            have ha3 : a.val = i + d := rfl
            have hb1 : ¬ b.val < i := by dsimp [b]; omega
            have hb2 : ¬ b.val < i + (d + 1) := by dsimp [b]; omega
            have hb3 : b.val = i + (d + 1) := by dsimp [b]; omega
            rw [if_neg ha1, if_neg ha2, if_pos ha3, if_neg hb1, if_neg hb2, if_pos hb3]
          · have hja : j ≠ a := by intro he; exact h3 (congrArg Fin.val he)
            have hjb : j ≠ b := by intro he; exact h4 (congrArg Fin.val he)
            rw [Equiv.swap_apply_of_ne_of_ne hja hjb, ih (by omega) j]
            have hlt : ¬ j.val < i + (d + 1) := by omega
            have heq : j.val ≠ i + (d + 1) := by omega
            rw [if_neg h1, if_neg h2, if_neg h3, if_neg h1, if_neg hlt, if_neg heq]

private def stepState (n k : ℕ) (f : Finset (Fin (2 * n)) → ℤ) (S : Finset (Fin (2 * n))) : ℤ :=
  ∑ x ∈ S,
    if hx : k ≤ x.val then
      let y : Fin (2 * n) := ⟨x.val - k, by omega⟩
      if y ∉ S then
        (-1 : ℤ) ^ ((S.filter fun z => y < z ∧ z < x).card) * f (insert y (S.erase x))
      else 0
    else 0

private lemma evalState_mul_pSum {n k : ℕ} (hk : 1 ≤ k) {P : MvPolynomial (Fin n) ℤ} (hP : IsAlt P)
    (S : Finset (Fin (2 * n))) :
    evalState (P * pSum n k) S = stepState n k (evalState P) S := by
  unfold evalState stepState
  by_cases hS : S.card = n
  · rw [dif_pos hS]
    unfold pSum
    rw [Finset.mul_sum, coeff_sum]
    have hbij : ∑ i : Fin n, coeff (descExp S hS) (P * X i ^ k) =
        ∑ x ∈ S,
          if hx : k ≤ x.val then
            let y : Fin (2 * n) := ⟨x.val - k, by omega⟩
            if y ∉ S then
              (-1 : ℤ) ^ ((S.filter fun z => y < z ∧ z < x).card) *
                if h : (insert y (S.erase x)).card = n then coeff (descExp (insert y (S.erase x)) h) P else 0
            else 0
          else 0 := by
      refine Finset.sum_bij (fun i _ => S.orderEmbOfFin hS (Fin.rev i)) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.orderEmbOfFin_mem S hS (Fin.rev i)
      · intro i₁ _ i₂ _ h
        exact Fin.rev_injective ((S.orderEmbOfFin hS).injective h)
      · intro x hx
        have hmem : x ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [Finset.range_orderEmbOfFin]
          exact hx
        obtain ⟨j, hj⟩ := hmem
        refine ⟨Fin.rev j, Finset.mem_univ _, ?_⟩
        simpa using hj
      · intro i _
        set emb := S.orderEmbOfFin hS
        set x : Fin (2 * n) := emb (Fin.rev i)
        have hxS : x ∈ S := Finset.orderEmbOfFin_mem S hS (Fin.rev i)
        have hdesc_i : (descExp S hS) i = x.val := by
          simp [descExp, x, emb]
        rw [coeff_mul_X_pow, hdesc_i]
        by_cases hkx : k ≤ x.val
        · rw [if_pos hkx, dif_pos hkx]
          set y : Fin (2 * n) := ⟨x.val - k, by omega⟩
          set e' : Fin n →₀ ℕ := descExp S hS - Finsupp.single i k
          have he'_i : e' i = y.val := by
            simp [e', hdesc_i, y]
          have he'_ne : ∀ j : Fin n, j ≠ i → e' j = (emb (Fin.rev j)).val := by
            intro j hj
            simp [e', descExp, emb, Finsupp.single_eq_of_ne hj]
          by_cases hyS : y ∈ S
          · rw [if_neg (not_not.mpr hyS)]
            have hmem : y ∈ Set.range emb := by
              rw [Finset.range_orderEmbOfFin]
              exact hyS
            obtain ⟨j₀, hj₀⟩ := hmem
            set j := Fin.rev j₀
            have hji : j ≠ i := by
              intro hji
              have hxy : y = x := by
                calc y = emb j₀ := hj₀.symm
                  _ = emb (Fin.rev j) := by simp [j]
                  _ = emb (Fin.rev i) := by rw [hji]
              have hv := congrArg Fin.val hxy
              dsimp [y] at hv
              omega
            have heq : e' j = e' i := by
              rw [he'_ne j hji, he'_i]
              simp [j, hj₀]
            exact isAlt_coeff_eq_zero_of_eq hP hji heq
          · rw [if_pos hyS]
            set T := insert y (S.erase x)
            have hT : T.card = n := by
              have hy_not : y ∉ S.erase x := fun h => hyS (Finset.mem_of_mem_erase h)
              rw [Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem hxS, hS]
              have hnpos : 1 ≤ n := by
                have := i.isLt
                omega
              omega
            rw [dif_pos hT]
            set c := (S.filter fun z => y < z ∧ z < x).card
            have hanti : StrictAnti (fun r : Fin n => emb (Fin.rev r)) := by
              intro r₁ r₂ hr
              exact emb.strictMono (Fin.rev_lt_rev.mpr hr)
            have hfilt_eq : S.filter (fun z => y < z ∧ z < x) =
                ((Finset.univ : Finset (Fin n)).filter (fun r => i < r ∧ y < emb (Fin.rev r))).image
                  (fun r => emb (Fin.rev r)) := by
              ext z
              simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hzS, hyz, hzx⟩
                have hmem : z ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hzS
                obtain ⟨j₀, rfl⟩ := hmem
                refine ⟨Fin.rev j₀, ⟨?_, ?_⟩, by simp⟩
                · have : emb j₀ < emb (Fin.rev i) := hzx
                  have : j₀ < Fin.rev i := emb.lt_iff_lt.mp this
                  have := Fin.rev_lt_rev.mpr this
                  simpa using this
                · simpa using hyz
              · rintro ⟨r, ⟨hir, hyr⟩, rfl⟩
                exact ⟨Finset.orderEmbOfFin_mem S hS (Fin.rev r), hyr, hanti hir⟩
            have hc_eq : c = ((Finset.univ : Finset (Fin n)).filter (fun r => i < r ∧ y < emb (Fin.rev r))).card := by
              rw [show c = (S.filter fun z => y < z ∧ z < x).card from rfl, hfilt_eq,
                Finset.card_image_of_injective _ hanti.injective]
            have hinterval : (Finset.univ : Finset (Fin n)).filter (fun r => i < r ∧ y < emb (Fin.rev r)) =
                (Finset.univ : Finset (Fin n)).filter (fun r => i.val < r.val ∧ r.val ≤ i.val + c) := by
              set A := (Finset.univ : Finset (Fin n)).filter (fun r => i < r ∧ y < emb (Fin.rev r))
              have hAcard : A.card = c := hc_eq.symm
              have hdown : ∀ r₁ r₂ : Fin n, i < r₁ → r₁ < r₂ → r₂ ∈ A → r₁ ∈ A := by
                intro r₁ r₂ hi1 h12 hr2
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hr2 ⊢
                exact ⟨hi1, lt_trans hr2.2 (hanti h12)⟩
              have hA_sub_I : ∀ r ∈ A, r.val ≤ i.val + c := by
                intro r hr
                have hir : i < r := (Finset.mem_filter.mp hr).2.1
                have hsub : (Finset.Ioc i r) ⊆ A := by
                  intro u hu
                  rw [Finset.mem_Ioc] at hu
                  rcases eq_or_lt_of_le hu.2 with rfl | hlt
                  · exact hr
                  · exact hdown u r hu.1 hlt hr
                have hcard := Finset.card_le_card hsub
                rw [hAcard, Fin.card_Ioc] at hcard
                omega
              have hc_lt : i.val + c < n := by
                have hsub : A ⊆ (Finset.univ : Finset (Fin n)).filter (fun r => i < r) := by
                  intro r hr
                  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                  exact hr.1
                have hcard := Finset.card_le_card hsub
                rw [hAcard] at hcard
                have hgt : ((Finset.univ : Finset (Fin n)).filter (fun r => i < r)).card = n - 1 - i.val := by
                  have : (Finset.univ : Finset (Fin n)).filter (fun r => i < r) = Finset.Ioi i := by
                    ext r; simp
                  rw [this, Fin.card_Ioi]
                omega
              apply Finset.eq_of_subset_of_card_le
              · intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨(Finset.mem_filter.mp hr).2.1, hA_sub_I r hr⟩
              · rw [hAcard]
                have hcard_rhs : ((Finset.univ : Finset (Fin n)).filter (fun r => i.val < r.val ∧ r.val ≤ i.val + c)).card = c := by
                  have hbij2 : ((Finset.univ : Finset (Fin n)).filter (fun r => i.val < r.val ∧ r.val ≤ i.val + c)).card =
                      (Finset.range c).card := by
                    refine Finset.card_bij (fun r hr => r.val - (i.val + 1)) ?_ ?_ ?_
                    · intro r hr
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                      rw [Finset.mem_range]; omega
                    · intro r₁ hr₁ r₂ hr₂ heq
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
                      apply Fin.ext; omega
                    · intro m hm
                      rw [Finset.mem_range] at hm
                      refine ⟨⟨i.val + 1 + m, by omega⟩, ?_, by show i.val + 1 + m - (i.val + 1) = m; omega⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show i.val < i.val + 1 + m; omega, by show i.val + 1 + m ≤ i.val + c; omega⟩
                  rw [hbij2, Finset.card_range]
                rw [hcard_rhs]
            have hc_lt : i.val + c < n := by
              have hsub : ((Finset.univ : Finset (Fin n)).filter (fun r => i < r ∧ y < emb (Fin.rev r))) ⊆
                  Finset.Ioi i := by
                intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi] at hr ⊢
                exact hr.1
              have hcard := Finset.card_le_card hsub
              rw [← hc_eq, Fin.card_Ioi] at hcard
              have hi_lt : i.val < n := i.isLt
              omega
            have hmid : ∀ r : Fin n, i.val < r.val → r.val ≤ i.val + c → y < emb (Fin.rev r) := by
              intro r h1 h2
              have hr : r ∈ (Finset.univ : Finset (Fin n)).filter (fun r => i.val < r.val ∧ r.val ≤ i.val + c) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
              rw [← hinterval] at hr
              exact (Finset.mem_filter.mp hr).2.2
            have hbelow : ∀ r : Fin n, i.val + c < r.val → emb (Fin.rev r) < y := by
              intro r hr
              have hnot : r ∉ (Finset.univ : Finset (Fin n)).filter (fun r => i < r ∧ y < emb (Fin.rev r)) := by
                rw [hinterval]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                omega
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
              have hle : emb (Fin.rev r) ≤ y := hnot (show i.val < r.val by omega)
              rcases eq_or_lt_of_le hle with heq | hlt
              · exfalso
                exact hyS (heq ▸ Finset.orderEmbOfFin_mem S hS (Fin.rev r))
              · exact hlt
            set τ : Equiv.Perm (Fin n) := swapChain n i.val c hc_lt
            let g : Fin n → Fin (2 * n) := fun j =>
              if j.val < i.val then emb (Fin.rev j)
              else if h1 : j.val < i.val + c then emb (Fin.rev ⟨j.val + 1, by omega⟩)
              else if j.val = i.val + c then y
              else emb (Fin.rev j)
            have hg_eq : ∀ j : Fin n, (g j).val = e' (τ j) := by
              intro j
              have hτ := swapChain_apply n i.val c hc_lt j
              dsimp only [g]
              by_cases h1 : j.val < i.val
              · rw [if_pos h1]
                have hτj : τ j = j := Fin.ext (by rw [hτ, if_pos h1])
                have hji : j ≠ i := by intro he; subst he; omega
                rw [hτj, he'_ne j hji]
              · rw [if_neg h1]
                by_cases h2 : j.val < i.val + c
                · rw [dif_pos h2]
                  have hτj : τ j = ⟨j.val + 1, by omega⟩ := Fin.ext (by rw [hτ, if_neg h1, if_pos h2])
                  have hne : (⟨j.val + 1, by omega⟩ : Fin n) ≠ i := by
                    intro he; have := congrArg Fin.val he; dsimp at this; omega
                  rw [hτj, he'_ne _ hne]
                · rw [dif_neg h2]
                  by_cases h3 : j.val = i.val + c
                  · rw [if_pos h3]
                    have hτj : τ j = i := Fin.ext (by rw [hτ, if_neg h1, if_neg h2, if_pos h3])
                    rw [hτj, he'_i]
                  · rw [if_neg h3]
                    have hτj : τ j = j := Fin.ext (by rw [hτ, if_neg h1, if_neg h2, if_neg h3])
                    have hji : j ≠ i := by intro he; subst he; omega
                    rw [hτj, he'_ne j hji]
            have hg_anti : StrictAnti g := by
              intro j₁ j₂ hj
              have hjv : j₁.val < j₂.val := hj
              have hgt_y : ∀ r : Fin n, r.val < i.val → y < emb (Fin.rev r) := by
                intro r hr
                have h1 : y < x := by show y.val < x.val; dsimp [y]; omega
                have h2 : x < emb (Fin.rev r) := hanti hr
                exact lt_trans h1 h2
              dsimp only [g]
              by_cases a1 : j₁.val < i.val
              · rw [if_pos a1]
                by_cases b1 : j₂.val < i.val
                · rw [if_pos b1]; exact hanti hj
                · rw [if_neg b1]
                  by_cases b2 : j₂.val < i.val + c
                  · rw [dif_pos b2]; exact hanti (show j₁.val < j₂.val + 1 by omega)
                  · rw [dif_neg b2]
                    by_cases b3 : j₂.val = i.val + c
                    · rw [if_pos b3]; exact hgt_y j₁ a1
                    · rw [if_neg b3]; exact hanti hj
              · rw [if_neg a1]
                by_cases a2 : j₁.val < i.val + c
                · rw [dif_pos a2]
                  have b1 : ¬ j₂.val < i.val := by omega
                  rw [if_neg b1]
                  by_cases b2 : j₂.val < i.val + c
                  · rw [dif_pos b2]; exact hanti (show j₁.val + 1 < j₂.val + 1 by omega)
                  · rw [dif_neg b2]
                    by_cases b3 : j₂.val = i.val + c
                    · rw [if_pos b3]; exact hmid ⟨j₁.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                    · rw [if_neg b3]
                      exact lt_trans (hbelow j₂ (by omega)) (hmid ⟨j₁.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
                · rw [dif_neg a2]
                  have b1 : ¬ j₂.val < i.val := by omega
                  have b2 : ¬ j₂.val < i.val + c := by omega
                  rw [if_neg b1, dif_neg b2]
                  by_cases a3 : j₁.val = i.val + c
                  · rw [if_pos a3]
                    have b3 : j₂.val ≠ i.val + c := by omega
                    rw [if_neg b3]
                    exact hbelow j₂ (by omega)
                  · rw [if_neg a3]
                    have b3 : j₂.val ≠ i.val + c := by omega
                    rw [if_neg b3]
                    exact hanti hj
            let fT : Fin n ↪o Fin (2 * n) :=
              OrderEmbedding.ofStrictMono (fun r => g (Fin.rev r))
                (fun r₁ r₂ hr => hg_anti (Fin.rev_lt_rev.mpr hr))
            have hfT_app : ∀ r : Fin n, fT r = g (Fin.rev r) := fun _ => rfl
            have hrangeT : Set.range fT = (T : Set (Fin (2 * n))) := by
              ext z
              simp only [Set.mem_range, Finset.mem_coe, T, Finset.mem_insert, Finset.mem_erase,
                hfT_app]
              constructor
              · rintro ⟨r, rfl⟩
                set j := Fin.rev r
                dsimp only [g]
                by_cases h1 : j.val < i.val
                · rw [if_pos h1]
                  right
                  refine ⟨?_, Finset.orderEmbOfFin_mem S hS (Fin.rev j)⟩
                  exact ne_of_gt (hanti h1)
                · rw [if_neg h1]
                  by_cases h2 : j.val < i.val + c
                  · rw [dif_pos h2]
                    right
                    refine ⟨?_, Finset.orderEmbOfFin_mem S hS (Fin.rev ⟨j.val + 1, by omega⟩)⟩
                    exact ne_of_lt (hanti (show i.val < j.val + 1 by omega))
                  · rw [dif_neg h2]
                    by_cases h3 : j.val = i.val + c
                    · rw [if_pos h3]; exact Or.inl rfl
                    · rw [if_neg h3]
                      right
                      refine ⟨?_, Finset.orderEmbOfFin_mem S hS (Fin.rev j)⟩
                      exact ne_of_lt (hanti (show i.val < j.val by omega))
              · rintro (rfl | ⟨hzx, hzS⟩)
                · refine ⟨Fin.rev ⟨i.val + c, hc_lt⟩, ?_⟩
                  rw [Fin.rev_rev]
                  dsimp only [g]
                  have h1 : ¬ i.val + c < i.val := by omega
                  have h2 : ¬ i.val + c < i.val + c := by omega
                  rw [if_neg h1, dif_neg h2, if_pos rfl]
                · have hmem : z ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hzS
                  obtain ⟨j₀, rfl⟩ := hmem
                  set u := Fin.rev j₀
                  have hui : u ≠ i := by
                    intro he
                    apply hzx
                    calc emb j₀ = emb (Fin.rev u) := by simp [u]
                      _ = emb (Fin.rev i) := by rw [he]
                  by_cases hu1 : u.val < i.val
                  · refine ⟨j₀, ?_⟩
                    change g u = emb j₀
                    dsimp only [g]
                    rw [if_pos hu1]
                    simp [u]
                  · by_cases hu2 : u.val ≤ i.val + c
                    · have hu_gt : i.val < u.val := by
                        have : u.val ≠ i.val := fun h => hui (Fin.ext h)
                        omega
                      refine ⟨Fin.rev ⟨u.val - 1, by omega⟩, ?_⟩
                      rw [Fin.rev_rev]
                      dsimp only [g]
                      have h1 : ¬ u.val - 1 < i.val := by omega
                      have h2 : u.val - 1 < i.val + c := by omega
                      rw [if_neg h1, dif_pos h2]
                      have hequ : (⟨u.val - 1 + 1, by omega⟩ : Fin n) = u := Fin.ext (by dsimp; omega)
                      rw [hequ]
                      simp [u]
                    · refine ⟨j₀, ?_⟩
                      change g u = emb j₀
                      dsimp only [g]
                      have h2 : ¬ u.val < i.val + c := by omega
                      have h3 : u.val ≠ i.val + c := by omega
                      rw [if_neg hu1, dif_neg h2, if_neg h3]
                      simp [u]
            have hembT : T.orderEmbOfFin hT = fT := orderEmbOfFin_eq_of_strictMono hT fT hrangeT
            have hdescT : descExp T hT = Finsupp.equivFunOnFinite.symm (fun j => e' (τ j)) := by
              ext j
              change (T.orderEmbOfFin hT (Fin.rev j)).val = e' (τ j)
              rw [hembT]
              show (g (Fin.rev (Fin.rev j))).val = e' (τ j)
              rw [Fin.rev_rev]
              exact hg_eq j
            have halt := isAlt_coeff_comp hP τ e'
            rw [← hdescT, sign_swapChain] at halt
            have hsq : (-1 : ℤ) ^ c * (-1 : ℤ) ^ c = 1 := by
              rw [← mul_pow]
              simp
            calc coeff e' P = 1 * coeff e' P := (one_mul _).symm
              _ = ((-1 : ℤ) ^ c * (-1 : ℤ) ^ c) * coeff e' P := by rw [hsq]
              _ = (-1 : ℤ) ^ c * ((-1 : ℤ) ^ c * coeff e' P) := by rw [mul_assoc]
              _ = (-1 : ℤ) ^ c * coeff (descExp T hT) P := by rw [halt]
        · rw [if_neg hkx, dif_neg hkx]
    exact hbij
  · rw [dif_neg hS]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hkx : k ≤ x.val
    · rw [dif_pos hkx]
      by_cases hyS : (⟨x.val - k, by omega⟩ : Fin (2 * n)) ∉ S
      · rw [if_pos hyS]
        have hT : (insert (⟨x.val - k, by omega⟩ : Fin (2 * n)) (S.erase x)).card ≠ n := by
          intro hT
          have hy_not : (⟨x.val - k, by omega⟩ : Fin (2 * n)) ∉ S.erase x :=
            fun h => hyS (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem hx] at hT
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
          omega
        dsimp only
        rw [dif_neg hT, mul_zero]
      · rw [if_neg hyS]
    · rw [dif_neg hkx]

private lemma stepState_dual {n k : ℕ} (hk : 1 ≤ k) (f : Finset (Fin (2 * n)) → ℤ)
    (S : Finset (Fin (2 * n))) :
    stepState n k (fun T => f (dualSet T)) S = (-1 : ℤ) ^ (k - 1) * stepState n k f (dualSet S) := by
  unfold stepState
  rw [Finset.mul_sum]
  set A := S.filter (fun x : Fin (2 * n) =>
    ∃ hx : k ≤ x.val, (⟨x.val - k, by omega⟩ : Fin (2 * n)) ∉ S)
  set B := (dualSet S).filter (fun x' : Fin (2 * n) =>
    ∃ hx' : k ≤ x'.val, (⟨x'.val - k, by omega⟩ : Fin (2 * n)) ∉ dualSet S)
  have hLHS : ∑ x ∈ S,
      (if hx : k ≤ x.val then
        if (⟨x.val - k, by omega⟩ : Fin (2 * n)) ∉ S then
          (-1 : ℤ) ^ ((S.filter fun z => (⟨x.val - k, by omega⟩ : Fin (2 * n)) < z ∧ z < x).card) *
            f (dualSet (insert ⟨x.val - k, by omega⟩ (S.erase x)))
        else 0
      else 0) =
      ∑ x ∈ A,
        if hx : k ≤ x.val then
          (-1 : ℤ) ^ ((S.filter fun z => (⟨x.val - k, by omega⟩ : Fin (2 * n)) < z ∧ z < x).card) *
            f (dualSet (insert ⟨x.val - k, by omega⟩ (S.erase x)))
        else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : k ≤ x.val
    · by_cases hy : (⟨x.val - k, by omega⟩ : Fin (2 * n)) ∉ S
      · simp [hx, hy]
      · simp [hx, hy]
    · simp [hx]
  have hRHS : ∑ x' ∈ dualSet S,
      (-1 : ℤ) ^ (k - 1) *
      (if hx' : k ≤ x'.val then
        if (⟨x'.val - k, by omega⟩ : Fin (2 * n)) ∉ dualSet S then
          (-1 : ℤ) ^ (((dualSet S).filter fun z' => (⟨x'.val - k, by omega⟩ : Fin (2 * n)) < z' ∧ z' < x').card) *
            f (insert ⟨x'.val - k, by omega⟩ ((dualSet S).erase x'))
        else 0
      else 0) =
      ∑ x' ∈ B,
        (-1 : ℤ) ^ (k - 1) *
        if hx' : k ≤ x'.val then
          (-1 : ℤ) ^ (((dualSet S).filter fun z' => (⟨x'.val - k, by omega⟩ : Fin (2 * n)) < z' ∧ z' < x').card) *
            f (insert ⟨x'.val - k, by omega⟩ ((dualSet S).erase x'))
        else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x' _
    by_cases hx' : k ≤ x'.val
    · by_cases hy' : (⟨x'.val - k, by omega⟩ : Fin (2 * n)) ∉ dualSet S
      · simp [hx', hy']
      · simp [hx', hy']
    · simp [hx']
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun x hx => Fin.rev ⟨x.val - k, by omega⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [A, Finset.mem_filter] at hx
    obtain ⟨hxS, hkx, hyS⟩ := hx
    set y : Fin (2 * n) := ⟨x.val - k, by omega⟩
    set x' : Fin (2 * n) := Fin.rev y
    have hxlt : x.val < 2 * n := x.isLt
    have hkx' : k ≤ x'.val := by
      dsimp [x', y]; omega
    have hy'_eq : (⟨x'.val - k, by omega⟩ : Fin (2 * n)) = Fin.rev x := by
      apply Fin.ext
      dsimp [x', y]; omega
    simp only [B, Finset.mem_filter]
    refine ⟨?_, hkx', ?_⟩
    · rw [mem_dualSet, Fin.rev_rev]; exact hyS
    · rw [hy'_eq, mem_dualSet, Fin.rev_rev]; exact not_not.mpr hxS
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [A, Finset.mem_filter] at hx₁ hx₂
    obtain ⟨_, hkx₁, _⟩ := hx₁
    obtain ⟨_, hkx₂, _⟩ := hx₂
    have h1 := Fin.rev_injective heq
    have h2 := congrArg Fin.val h1
    dsimp at h2
    apply Fin.ext
    omega
  · intro x' hx'
    simp only [B, Finset.mem_filter] at hx'
    obtain ⟨hx'D, hkx', hy'D⟩ := hx'
    set y' : Fin (2 * n) := ⟨x'.val - k, by omega⟩
    set x : Fin (2 * n) := Fin.rev y'
    have hx'lt : x'.val < 2 * n := x'.isLt
    have hxS : x ∈ S := by
      rw [mem_dualSet] at hy'D
      exact not_not.mp hy'D
    have hkx : k ≤ x.val := by
      dsimp [x, y']; omega
    have hy_eq : (⟨x.val - k, by omega⟩ : Fin (2 * n)) = Fin.rev x' := by
      apply Fin.ext
      dsimp [x, y']; omega
    refine ⟨x, ?_, ?_⟩
    · simp only [A, Finset.mem_filter]
      refine ⟨hxS, hkx, ?_⟩
      rw [hy_eq]
      exact mem_dualSet.mp hx'D
    · rw [hy_eq, Fin.rev_rev]
  · intro x hx
    simp only [A, Finset.mem_filter] at hx
    obtain ⟨hxS, hkx, hyS⟩ := hx
    set y : Fin (2 * n) := ⟨x.val - k, by omega⟩
    set x' : Fin (2 * n) := Fin.rev y
    have hxlt : x.val < 2 * n := x.isLt
    have hkx' : k ≤ x'.val := by
      dsimp [x', y]; omega
    have hy'_eq : (⟨x'.val - k, by omega⟩ : Fin (2 * n)) = Fin.rev x := by
      apply Fin.ext
      dsimp [x', y]; omega
    rw [dif_pos hkx, dif_pos hkx']
    have hset : dualSet (insert y (S.erase x)) = insert ⟨x'.val - k, by omega⟩ ((dualSet S).erase x') := by
      rw [hy'_eq]
      ext z
      rw [mem_dualSet]
      simp only [Finset.mem_insert, Finset.mem_erase, mem_dualSet]
      have hne_yx : Fin.rev x ≠ x' := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [x', y] at hv
        omega
      have hrev_y : Fin.rev z = y ↔ z = x' := by
        constructor
        · intro h; dsimp [x']; rw [← h, Fin.rev_rev]
        · intro h; rw [h]; exact Fin.rev_rev y
      have hrev_x : Fin.rev z = x ↔ z = Fin.rev x := by
        constructor
        · intro h; rw [← h, Fin.rev_rev]
        · intro h; rw [h, Fin.rev_rev]
      rw [hrev_y, ne_eq, hrev_x]
      by_cases hzx : z = Fin.rev x
      · subst hzx; simp [hne_yx]
      · simp [hzx]
    have hcard_dual : ((dualSet S).filter fun z' => (⟨x'.val - k, by omega⟩ : Fin (2 * n)) < z' ∧ z' < x').card =
        (Sᶜ.filter fun z => y < z ∧ z < x).card := by
      rw [hy'_eq]
      refine Finset.card_bij (fun z' _ => Fin.rev z') ?_ ?_ ?_
      · intro z' hz'
        simp only [Finset.mem_filter, mem_dualSet, Finset.mem_compl] at hz' ⊢
        refine ⟨hz'.1, ?_, ?_⟩
        · simpa [x'] using Fin.rev_lt_rev.mpr hz'.2.2
        · simpa using Fin.rev_lt_rev.mpr hz'.2.1
      · intro z₁ _ z₂ _ h; exact Fin.rev_injective h
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_compl] at hz
        refine ⟨Fin.rev z, ?_, Fin.rev_rev z⟩
        simp only [Finset.mem_filter, mem_dualSet, Fin.rev_rev]
        refine ⟨hz.1, Fin.rev_lt_rev.mpr hz.2.2, Fin.rev_lt_rev.mpr hz.2.1⟩
    have hcard_sum : (S.filter fun z => y < z ∧ z < x).card +
        ((dualSet S).filter fun z' => (⟨x'.val - k, by omega⟩ : Fin (2 * n)) < z' ∧ z' < x').card = k - 1 := by
      rw [hcard_dual, ← Finset.card_union_of_disjoint]
      · have hunion : (S.filter fun z => y < z ∧ z < x) ∪ (Sᶜ.filter fun z => y < z ∧ z < x) =
            (Finset.univ : Finset (Fin (2 * n))).filter (fun z => y < z ∧ z < x) := by
          ext z
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
          tauto
        rw [hunion]
        have hbij : ((Finset.univ : Finset (Fin (2 * n))).filter (fun z => y < z ∧ z < x)).card =
            (Finset.range (k - 1)).card := by
          refine Finset.card_bij (fun z _ => z.val - (y.val + 1)) ?_ ?_ ?_
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            have h1 : y.val < z.val := hz.1
            have h2 : z.val < x.val := hz.2
            rw [Finset.mem_range]; dsimp [y] at h1 ⊢; omega
          · intro z₁ hz₁ z₂ hz₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
            have h1 : y.val < z₁.val := hz₁.1
            have h2 : y.val < z₂.val := hz₂.1
            apply Fin.ext; omega
          · intro m hm
            rw [Finset.mem_range] at hm
            refine ⟨⟨y.val + 1 + m, by dsimp [y]; omega⟩, ?_, by dsimp; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · show y.val < y.val + 1 + m; omega
            · show y.val + 1 + m < x.val; dsimp [y]; omega
        rw [hbij, Finset.card_range]
      · rw [Finset.disjoint_left]
        intro z h1 h2
        simp only [Finset.mem_filter, Finset.mem_compl] at h1 h2
        exact h2.1 h1.1
    rw [hset, ← mul_assoc]
    congr 1
    set c₁ := (S.filter fun z => y < z ∧ z < x).card
    set c₂ := ((dualSet S).filter fun z' => (⟨x'.val - k, by omega⟩ : Fin (2 * n)) < z' ∧ z' < x').card
    have hpow : (-1 : ℤ) ^ c₁ = (-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ c₂ := by
      rw [← hcard_sum, pow_add, mul_assoc, ← pow_add]
      have heven : (-1 : ℤ) ^ (c₂ + c₂) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      rw [heven, mul_one]
    exact hpow

private lemma stepState_const_mul {n k : ℕ} (c : ℤ) (f : Finset (Fin (2 * n)) → ℤ)
    (S : Finset (Fin (2 * n))) :
    stepState n k (fun T => c * f T) S = c * stepState n k f S := by
  unfold stepState
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h1 : k ≤ x.val
  · rw [dif_pos h1, dif_pos h1]
    by_cases h2 : (⟨x.val - k, by omega⟩ : Fin (2 * n)) ∉ S
    · rw [if_pos h2, if_pos h2]; ring
    · rw [if_neg h2, if_neg h2, mul_zero]
  · rw [dif_neg h1, dif_neg h1, mul_zero]

private lemma evalState_prod_dual {n : ℕ} (M : Multiset ℕ) (hM : ∀ k ∈ M, 1 ≤ k)
    (S : Finset (Fin (2 * n))) :
    evalState (deltaPoly n * (M.map (pSum n)).prod) (dualSet S) =
      (-1 : ℤ) ^ (M.sum - M.card) * evalState (deltaPoly n * (M.map (pSum n)).prod) S := by
  induction M using Multiset.induction_on generalizing S with
  | empty =>
    simp [evalState_deltaPoly_dual]
  | cons k M ih =>
    have hk : 1 ≤ k := hM k (Multiset.mem_cons_self k M)
    have hM' : ∀ m ∈ M, 1 ≤ m := fun m hm => hM m (Multiset.mem_cons_of_mem hm)
    have hcard_le : M.card ≤ M.sum := by
      simpa using Multiset.card_nsmul_le_sum hM'
    set P := deltaPoly n * (M.map (pSum n)).prod
    have hP : IsAlt P := isAlt_mul_prod_pSum (isAlt_deltaPoly n) M
    have hmul : deltaPoly n * ((k ::ₘ M).map (pSum n)).prod = P * pSum n k := by
      rw [Multiset.map_cons, Multiset.prod_cons]
      dsimp [P]
      ring
    rw [hmul, evalState_mul_pSum hk hP, evalState_mul_pSum hk hP]
    have hsd := stepState_dual hk (evalState P) S
    have hsq : (-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (k - 1) = 1 := by
      rw [← mul_pow]; simp
    have hflip : stepState n k (evalState P) (dualSet S) =
        (-1 : ℤ) ^ (k - 1) * stepState n k (fun T => evalState P (dualSet T)) S := by
      calc stepState n k (evalState P) (dualSet S)
          = 1 * stepState n k (evalState P) (dualSet S) := (one_mul _).symm
        _ = ((-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (k - 1)) * stepState n k (evalState P) (dualSet S) := by rw [hsq]
        _ = (-1 : ℤ) ^ (k - 1) * ((-1 : ℤ) ^ (k - 1) * stepState n k (evalState P) (dualSet S)) := by rw [mul_assoc]
        _ = (-1 : ℤ) ^ (k - 1) * stepState n k (fun T => evalState P (dualSet T)) S := by rw [hsd]
    rw [hflip]
    have hih_fun : (fun T => evalState P (dualSet T)) =
        (fun T => (-1 : ℤ) ^ (M.sum - M.card) * evalState P T) := by
      ext T
      exact ih hM' T
    rw [hih_fun, stepState_const_mul, ← mul_assoc, ← pow_add]
    have hexp : (k - 1) + (M.sum - M.card) = (k ::ₘ M).sum - (k ::ₘ M).card := by
      rw [Multiset.sum_cons, Multiset.card_cons]
      omega
    rw [hexp]

private lemma dualSet_betaSet_of_selfConj {n : ℕ} (p : Nat.Partition n)
    (hsc : ∀ i : Fin n, row p i.val = col p i.val) :
    dualSet (betaSet p) = betaSet p := by
  unfold dualSet
  rw [← gammaSet_eq_compl_betaSet, gammaSet, betaSet, Finset.image_image]
  congr 1
  ext i
  show (Fin.rev (gammaVal p i)).val = (betaVal p i).val
  rw [Fin.val_rev]
  dsimp [gammaVal, betaVal]
  have hci := col_le_n p i.val
  have hrc := hsc i
  omega

private lemma descExp_betaSet {n : ℕ} (p : Nat.Partition n) :
    descExp (betaSet p) (card_betaSet p) = betaExp p := by
  let f : Fin n ↪o Fin (2 * n) :=
    OrderEmbedding.ofStrictMono (fun k : Fin n => betaVal p (Fin.rev k))
      (fun k₁ k₂ hk => betaVal_strictAnti p (Fin.rev_lt_rev.mpr hk))
  have hf_app : ∀ k : Fin n, f k = betaVal p (Fin.rev k) := fun _ => rfl
  have hrange : Set.range f = (betaSet p : Set (Fin (2 * n))) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, betaSet, Finset.mem_image, Finset.mem_univ,
      true_and, hf_app]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨Fin.rev k, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨Fin.rev i, by rw [Fin.rev_rev]⟩
  have hemb : (betaSet p).orderEmbOfFin (card_betaSet p) = f :=
    orderEmbOfFin_eq_of_strictMono (card_betaSet p) f hrange
  ext i
  change ((betaSet p).orderEmbOfFin (card_betaSet p) (Fin.rev i)).val = (betaVal p i).val
  rw [hemb]
  show (betaVal p (Fin.rev (Fin.rev i))).val = (betaVal p i).val
  rw [Fin.rev_rev]

private lemma selfConj_odd_imp_chi_eq_zero {n : ℕ} (p q : Nat.Partition n)
    (hsc : ∀ i : Fin n, row p i.val = col p i.val)
    (hodd : Odd (n - q.parts.card)) : chi p q = 0 := by
  have hM : ∀ k ∈ q.parts, 1 ≤ k := fun k hk => q.parts_pos hk
  have hdual := evalState_prod_dual q.parts hM (betaSet p)
  rw [dualSet_betaSet_of_selfConj p hsc, q.parts_sum, hodd.neg_one_pow] at hdual
  have heval : evalState (deltaPoly n * (q.parts.map (pSum n)).prod) (betaSet p) = chi p q := by
    unfold evalState
    rw [dif_pos (card_betaSet p), descExp_betaSet, chi_eq_coeff]
  rw [heval] at hdual
  omega

end OMA.P_mo_511288_H2

theorem OMA.solution : OMA.R_mo_511288_R1.H2 := by
  intro n p q _ hd
  rcases hd with hs | ⟨hsc, hodd⟩
  · exact OMA.P_mo_511288_H2.stanley_imp_chi_eq_zero p q hs
  · exact OMA.P_mo_511288_H2.selfConj_odd_imp_chi_eq_zero p q hsc hodd
