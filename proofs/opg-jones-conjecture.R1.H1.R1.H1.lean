import OMAReductions.R_opg_jones_conjecture_R1_H1_R1

-- Step opg-jones-conjecture.R1.H1.R1.H1: hypothesis H1 of reduction opg-jones-conjecture.R1.H1.R1
-- Credit: @asher-lanzone
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-120211.R1.H1.lean (via LTS Wiki)

open Set
open scoped BigOperators Classical

namespace JonesH1

abbrev Point := ℝ × ℝ

abbrev Edge {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {uv : Fin n × Fin n // uv.1 < uv.2 ∧ G.Adj uv.1 uv.2}

def Planar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (v : Fin n → Point) (p : Edge G → ℝ → Point),
    Function.Injective v ∧
    (∀ e, ContinuousOn (p e) (Icc 0 1) ∧ InjOn (p e) (Icc 0 1) ∧
      p e 0 = v e.val.1 ∧ p e 1 = v e.val.2 ∧
      Disjoint (p e '' Ioo 0 1) (range v)) ∧
    ∀ e f, e ≠ f → Disjoint (p e '' Ioo 0 1) (p f '' Ioo 0 1)

def mkEdge {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (h : G.Adj u v) : Edge G :=
  if hlt : u < v then ⟨(u, v), hlt, h⟩
  else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) (G.ne_of_adj h).symm, h.symm⟩

def K5 : SimpleGraph (Fin 5) := ⊤

def K33 : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)
  symm := ⟨fun _ _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun u h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

def IsSubdiv {m n : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n)),
    (∀ e : Edge H, (P e).IsChain G.Adj ∧ (P e).Nodup ∧
      (P e).head? = some (φ e.val.1) ∧ (P e).getLast? = some (φ e.val.2)) ∧
    (∀ e : Edge H, ∀ v ∈ (P e).tail.dropLast, v ∉ Set.range φ) ∧
    (∀ e₁ e₂ : Edge H, e₁ ≠ e₂ →
      Disjoint ((P e₁).tail.dropLast.toFinset) ((P e₂).tail.dropLast.toFinset))

def HasKuratowski {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  IsSubdiv K5 G ∨ IsSubdiv K33 G

lemma mem_list_eq_head_or_last_or_mid {α : Type*} {l : List α} {a b x : α}
    (hh : l.head? = some a) (hl : l.getLast? = some b) (hx : x ∈ l) :
    x = a ∨ x = b ∨ x ∈ l.tail.dropLast := by
  cases l with
  | nil => simp at hh
  | cons u t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact Or.inl rfl
    · cases ht : t with
      | nil => simp [ht] at hxt
      | cons w r =>
        rw [ht] at hxt hl
        simp only [List.tail_cons]
        have hsplit := List.dropLast_append_getLast (List.cons_ne_nil w r)
        have hlast_eq : (w :: r).getLast (List.cons_ne_nil w r) = b := by
          have : (u :: w :: r).getLast? = some ((w :: r).getLast (List.cons_ne_nil w r)) := by
            simp [List.getLast?_eq_some_getLast]
          rw [hl] at this; exact Option.some.inj this.symm
        rw [← hsplit, List.mem_append, List.mem_singleton, hlast_eq] at hxt
        rcases hxt with hmid | rfl
        · exact Or.inr (Or.inr hmid)
        · exact Or.inr (Or.inl rfl)

lemma mem_of_isChain_adj_pair {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} {u v : α}, l.IsChain R → (u, v) ∈ l.zip l.tail → R u v ∧ u ∈ l ∧ v ∈ l
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: t, u, v, hc, hmem => by
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
    rw [List.isChain_cons_cons] at hc
    rcases hmem with ⟨rfl, rfl⟩ | hrest
    · exact ⟨hc.1, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨hr, hu, hv⟩ := mem_of_isChain_adj_pair hc.2 hrest
      exact ⟨hr, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩

/-! ### Part 2: Van Kampen / Hanani–Tutte Nonplanarity of Kuratowski Subdivisions -/

/-! #### 2A: Discrete Argument Change and Grid Homotopy Invariance (Zero JCT) -/

/-- Identify `Point = ℝ × ℝ` with `ℂ`. -/
def toC (q : Point) : ℂ := ⟨q.1, q.2⟩

lemma toC_continuous : Continuous toC :=
  (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul
      (continuous_const : Continuous fun _ : Point => Complex.I)) |>.congr fun q => by
      apply Complex.ext <;> simp [toC]

lemma toC_injective : Function.Injective toC := fun _ _ h =>
  Prod.ext (congr_arg Complex.re h) (congr_arg Complex.im h)

lemma toC_sub (p q : Point) : toC p - toC q = ⟨p.1 - q.1, p.2 - q.2⟩ := by
  apply Complex.ext <;> simp [toC]

/-- Principal argument step `argStep z w = Im(Log(w / z)) = (w / z).arg`. -/
noncomputable def argStep (z w : ℂ) : ℝ :=
  (Complex.log (w / z)).im

lemma argStep_eq_arg (z w : ℂ) : argStep z w = (w / z).arg := by
  simp [argStep, Complex.log_im]

lemma argStep_self {z : ℂ} (hz : z ≠ 0) : argStep z z = 0 := by
  rw [argStep_eq_arg, div_self hz, Complex.arg_one]

lemma argStep_neg (z w : ℂ) : argStep (-z) (-w) = argStep z w := by
  rw [argStep_eq_arg, argStep_eq_arg, neg_div_neg_eq]

lemma abs_arg_lt_pi_div_four {u : ℂ} (hre : 0 < u.re) (him : |u.im| < u.re) :
    |u.arg| < Real.pi / 4 := by
  have hu : u ≠ 0 := fun h => by simp [h] at hre
  have hcos_pos : 0 < Real.cos u.arg := by
    rw [Complex.cos_arg hu]; exact div_pos hre (norm_pos_iff.mpr hu)
  have hmem := Complex.arg_mem_Ioc u
  have hlo : -(Real.pi / 2) < u.arg := by
    by_contra hle; push Not at hle
    have hcos_le : Real.cos u.arg ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hmem.1])
    linarith
  have hhi : u.arg < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hcos_le : Real.cos u.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hmem.2])
    linarith
  have htan : Real.tan u.arg = u.im / u.re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hu]
    field_simp [(norm_pos_iff.mpr hu).ne']
  have harg_eq : u.arg = Real.arctan (u.im / u.re) := by
    rw [← htan, Real.arctan_tan hlo hhi]
  rw [harg_eq, abs_lt]
  have hdiv : -1 < u.im / u.re ∧ u.im / u.re < 1 := by
    rw [← abs_lt, abs_div, abs_of_pos hre]
    exact (div_lt_one hre).mpr him
  constructor
  · calc -(Real.pi / 4) = Real.arctan (-1) := by rw [Real.arctan_neg, Real.arctan_one]
      _ < Real.arctan (u.im / u.re) := Real.arctan_strictMono hdiv.1
  · calc Real.arctan (u.im / u.re) < Real.arctan 1 := Real.arctan_strictMono hdiv.2
      _ = Real.pi / 4 := Real.arctan_one

lemma abs_argStep_lt_pi_div_four {z w : ℂ} (hz : z ≠ 0) (hclose : ‖w - z‖ < ‖z‖ / 2) :
    |argStep z w| < Real.pi / 4 ∧ 0 < (w / z).re := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hdiv : ‖w / z - 1‖ < 1 / 2 := by
    have hrew : w / z - 1 = (w - z) / z := by field_simp [hz]
    rw [hrew, norm_div, div_lt_iff₀ hzn]
    linarith
  have hre : 1 / 2 < (w / z).re := by
    have h1 := Complex.abs_re_le_norm (w / z - 1)
    rw [Complex.sub_re, Complex.one_re] at h1
    linarith [(abs_lt.mp (lt_of_le_of_lt h1 hdiv)).1]
  have him : |(w / z).im| < 1 / 2 := by
    have h1 := Complex.abs_im_le_norm (w / z - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero] at h1
    exact lt_of_le_of_lt h1 hdiv
  rw [argStep_eq_arg]
  exact ⟨abs_arg_lt_pi_div_four (by linarith) (by linarith), by linarith⟩

lemma exp_I_mul_argStep {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    Complex.exp ((argStep z w : ℂ) * Complex.I) = (w / z) / (‖w / z‖ : ℂ) := by
  have hne : w / z ≠ 0 := div_ne_zero hw hz
  have hnorm_ne : (‖w / z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hne).ne'
  rw [argStep_eq_arg, eq_div_iff hnorm_ne, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I (w / z)

lemma real_eq_zero_of_exp_eq_one_of_abs_lt {S : ℝ}
    (hexp : Complex.exp ((S : ℂ) * Complex.I) = 1) (hS : |S| < 2 * Real.pi) : S = 0 := by
  rcases Complex.exp_eq_one_iff.mp hexp with ⟨k, hk⟩
  have hSk : S = (k : ℝ) * (2 * Real.pi) := by
    have h1 : (S : ℂ) * Complex.I = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
  have hk0 : k = 0 := by
    rw [hSk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hS
    have hlt1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    rcases abs_lt.mp hlt1 with ⟨hl, hr⟩
    have hl' : (-1 : ℤ) < k := by exact_mod_cast hl
    have hr' : k < 1 := by exact_mod_cast hr
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hSk
  exact hSk

lemma argStep_antisymm {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h1 : |argStep z w| < Real.pi / 4) (h2 : |argStep w z| < Real.pi / 4) :
    argStep w z = -argStep z w := by
  have hS_lt : |argStep z w + argStep w z| < 2 * Real.pi := by
    have htri := abs_add_le (argStep z w) (argStep w z)
    linarith [Real.pi_pos]
  have hexp1 : Complex.exp (((argStep z w + argStep w z : ℝ) : ℂ) * Complex.I) = 1 := by
    simp only [Complex.ofReal_add, add_mul, Complex.exp_add,
      exp_I_mul_argStep hz hw, exp_I_mul_argStep hw hz]
    have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
    have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
    simp only [norm_div, Complex.ofReal_div]
    field_simp [hz, hw, hnz, hnw]
  linarith [real_eq_zero_of_exp_eq_one_of_abs_lt hexp1 hS_lt]

lemma argStep_square_eq_zero {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : |argStep a b| < Real.pi / 4) (hbc : |argStep b c| < Real.pi / 4)
    (hcd : |argStep c d| < Real.pi / 4) (hda : |argStep d a| < Real.pi / 4) :
    argStep a b + argStep b c + argStep c d + argStep d a = 0 := by
  have hS_lt : |argStep a b + argStep b c + argStep c d + argStep d a| < 2 * Real.pi := by
    have h1 := abs_add_le (argStep a b + argStep b c + argStep c d) (argStep d a)
    have h2 := abs_add_le (argStep a b + argStep b c) (argStep c d)
    have h3 := abs_add_le (argStep a b) (argStep b c)
    linarith [Real.pi_pos]
  have hexp1 : Complex.exp (((argStep a b + argStep b c + argStep c d + argStep d a : ℝ) : ℂ) * Complex.I) = 1 := by
    simp only [Complex.ofReal_add, add_mul, Complex.exp_add,
      exp_I_mul_argStep ha hb, exp_I_mul_argStep hb hc,
      exp_I_mul_argStep hc hd, exp_I_mul_argStep hd ha]
    have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr ha).ne'
    have hnb : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hb).ne'
    have hnc : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hc).ne'
    have hnd : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hd).ne'
    simp only [norm_div, Complex.ofReal_div]
    field_simp [ha, hb, hc, hd, hna, hnb, hnc, hnd]
  exact real_eq_zero_of_exp_eq_one_of_abs_lt hexp1 hS_lt

/-- Small-ball cocycle identity: if `a, b` both lie within angle `< π/4` of `c`,
then `argStep a b = argStep c b - argStep c a`. -/
lemma argStep_triangle {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hca : |argStep c a| < Real.pi / 4) (hcb : |argStep c b| < Real.pi / 4) :
    argStep a b = argStep c b - argStep c a := by
  have hab_le : |argStep a b| ≤ Real.pi := by
    rw [argStep_eq_arg]
    exact Complex.abs_arg_le_pi (b / a)
  have hS_lt : |argStep a b - (argStep c b - argStep c a)| < 2 * Real.pi := by
    have h1 := abs_sub (argStep a b) (argStep c b - argStep c a)
    have h2 := abs_sub (argStep c b) (argStep c a)
    linarith [Real.pi_pos]
  have hexp1 : Complex.exp (((argStep a b - (argStep c b - argStep c a) : ℝ) : ℂ) * Complex.I) = 1 := by
    simp only [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      exp_I_mul_argStep ha hb, exp_I_mul_argStep hc hb, exp_I_mul_argStep hc ha]
    have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr ha).ne'
    have hnb : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hb).ne'
    have hnc : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hc).ne'
    simp only [norm_div, Complex.ofReal_div]
    field_simp [ha, hb, hc, hna, hnb, hnc]
  linarith [real_eq_zero_of_exp_eq_one_of_abs_lt hexp1 hS_lt]

/-- Discrete `N × N` grid homotopy invariance of `argStep` around `[0, 1]²`. -/
lemma grid_argStep_homotopy {E : ℝ × ℝ → ℂ} {N : ℕ} (hN : 0 < N)
    (hE_ne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, E p ≠ 0)
    (hstep : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      dist p q ≤ 1 / (N : ℝ) → ‖E q - E p‖ < ‖E p‖ / 2) :
    (∑ i ∈ Finset.range N, argStep (E ((i : ℝ) / N, 0)) (E (((i + 1 : ℕ) : ℝ) / N, 0))) +
    (∑ j ∈ Finset.range N, argStep (E (1, (j : ℝ) / N)) (E (1, ((j + 1 : ℕ) : ℝ) / N))) =
    (∑ j ∈ Finset.range N, argStep (E (0, (j : ℝ) / N)) (E (0, ((j + 1 : ℕ) : ℝ) / N))) +
    (∑ i ∈ Finset.range N, argStep (E ((i : ℝ) / N, 1)) (E (((i + 1 : ℕ) : ℝ) / N, 1))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let pt : ℕ → ℕ → ℝ × ℝ := fun i j => ((i : ℝ) / N, (j : ℝ) / N)
  have hpt_mem : ∀ i j, i ≤ N → j ≤ N → pt i j ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro i j hi hj
    refine ⟨⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hi)⟩,
      ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hj)⟩⟩
  have hdist_h : ∀ i j, dist (pt i j) (pt (i + 1) j) ≤ 1 / (N : ℝ) := by
    intro i j
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    have heq : (i : ℝ) / N - ((i + 1 : ℕ) : ℝ) / N = -(1 / (N : ℝ)) := by push_cast; ring
    rw [heq, abs_neg, abs_of_pos (one_div_pos.mpr hNpos), max_eq_left (one_div_pos.mpr hNpos).le]
  have hdist_v : ∀ i j, dist (pt i j) (pt i (j + 1)) ≤ 1 / (N : ℝ) := by
    intro i j
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    have heq : (j : ℝ) / N - ((j + 1 : ℕ) : ℝ) / N = -(1 / (N : ℝ)) := by push_cast; ring
    rw [heq, abs_neg, abs_of_pos (one_div_pos.mpr hNpos), max_eq_right (one_div_pos.mpr hNpos).le]
  have hcell : ∀ i < N, ∀ j < N,
      (argStep (E (pt i j)) (E (pt (i + 1) j)) - argStep (E (pt i (j + 1))) (E (pt (i + 1) (j + 1)))) +
      (argStep (E (pt (i + 1) j)) (E (pt (i + 1) (j + 1))) - argStep (E (pt i j)) (E (pt i (j + 1)))) = 0 := by
    intro i hi j hj
    have h00 := hpt_mem i j hi.le hj.le
    have h10 := hpt_mem (i + 1) j hi hj.le
    have h11 := hpt_mem (i + 1) (j + 1) hi hj
    have h01 := hpt_mem i (j + 1) hi.le hj
    have ha := hE_ne _ h00; have hb := hE_ne _ h10; have hc := hE_ne _ h11; have hd := hE_ne _ h01
    have hab := (abs_argStep_lt_pi_div_four ha (hstep _ h00 _ h10 (hdist_h i j))).1
    have hbc := (abs_argStep_lt_pi_div_four hb (hstep _ h10 _ h11 (hdist_v (i + 1) j))).1
    have hcd := (abs_argStep_lt_pi_div_four hc (hstep _ h11 _ h01 (by rw [dist_comm]; exact hdist_h i (j + 1)))).1
    have hda := (abs_argStep_lt_pi_div_four hd (hstep _ h01 _ h00 (by rw [dist_comm]; exact hdist_v i j))).1
    have hdc := (abs_argStep_lt_pi_div_four hd (hstep _ h01 _ h11 (hdist_h i (j + 1)))).1
    have had := (abs_argStep_lt_pi_div_four ha (hstep _ h00 _ h01 (hdist_v i j))).1
    have hsq := argStep_square_eq_zero ha hb hc hd hab hbc hcd hda
    have hrev1 := argStep_antisymm hd hc hdc hcd
    have hrev2 := argStep_antisymm ha hd had hda
    linarith
  have hsum0 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      ((argStep (E (pt i j)) (E (pt (i + 1) j)) - argStep (E (pt i (j + 1))) (E (pt (i + 1) (j + 1)))) +
       (argStep (E (pt (i + 1) j)) (E (pt (i + 1) (j + 1))) - argStep (E (pt i j)) (E (pt i (j + 1))))) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
      hcell i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  simp_rw [Finset.sum_add_distrib] at hsum0
  have htele1 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (argStep (E (pt i j)) (E (pt (i + 1) j)) - argStep (E (pt i (j + 1))) (E (pt (i + 1) (j + 1)))) =
      (∑ i ∈ Finset.range N, argStep (E (pt i 0)) (E (pt (i + 1) 0))) -
      (∑ i ∈ Finset.range N, argStep (E (pt i N)) (E (pt (i + 1) N))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_range_sub' (fun j => argStep (E (pt i j)) (E (pt (i + 1) j))) N
  have htele2 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (argStep (E (pt (i + 1) j)) (E (pt (i + 1) (j + 1))) - argStep (E (pt i j)) (E (pt i (j + 1)))) =
      (∑ j ∈ Finset.range N, argStep (E (pt N j)) (E (pt N (j + 1)))) -
      (∑ j ∈ Finset.range N, argStep (E (pt 0 j)) (E (pt 0 (j + 1)))) := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_range_sub (fun i => argStep (E (pt i j)) (E (pt i (j + 1)))) N
  rw [htele1, htele2] at hsum0
  have hN1 : (N : ℝ) / (N : ℝ) = 1 := div_self hNpos.ne'
  simp only [pt, Nat.cast_zero, zero_div, hN1] at hsum0
  linarith

/-- Discrete argument sum of `γ : ℝ → ℂ` over `N` uniform steps on `[0, 1]`. -/
noncomputable def gridSum (γ : ℝ → ℂ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, argStep (γ ((i : ℝ) / N)) (γ (((i + 1 : ℕ) : ℝ) / N))

/-- Step fineness predicate for `γ` on `[0, 1]`. -/
def IsFineN (γ : ℝ → ℂ) (N : ℕ) : Prop :=
  0 < N ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ 1 / (N : ℝ) →
    ‖γ t - γ s‖ < ‖γ s‖ / 2

lemma exists_isFineN {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) : ∃ N, IsFineN γ N := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ (continuous_norm.comp_continuousOn hcont)
  have hm_pos : 0 < ‖γ t₀‖ := norm_pos_iff.mpr (hne t₀ ht₀)
  have hunif : UniformContinuousOn γ (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (‖γ t₀‖ / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN
    linarith [one_div_pos.mpr hδ_pos]
  refine ⟨N, hNpos, fun s hs t ht hst => ?_⟩
  have hdist_lt : dist t s < δ := by
    rw [Real.dist_eq, abs_sub_comm]
    have h1 : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
      have := (div_lt_iff₀ hδ_pos).mp hN
      linarith
    exact lt_of_le_of_lt hst h1
  have hlt := hδ t ht s hs hdist_lt
  rw [dist_eq_norm] at hlt
  have hle : ‖γ t₀‖ ≤ ‖γ s‖ := hmin hs
  linarith

lemma gridSum_mul_eq {γ : ℝ → ℂ} {N M : ℕ} (hfine : IsFineN γ N) (hM : 0 < M)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) :
    gridSum γ (N * M) = gridSum γ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hfine.1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNMpos : (0 : ℝ) < ((N * M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hfine.1 hM)
  -- Split range (N * M) into double sum over i < N, r < M
  have hsplit : gridSum γ (N * M) =
      ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range M,
        argStep (γ (((i * M + r : ℕ) : ℝ) / (N * M : ℕ)))
                (γ (((i * M + (r + 1) : ℕ) : ℝ) / (N * M : ℕ))) := by
    unfold gridSum
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun k => (k / M, k % M)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt k hM⟩
    · intro k₁ _ k₂ _ heq
      have h1 := congr_arg Prod.fst heq
      have h2 := congr_arg Prod.snd heq
      dsimp only at h1 h2
      have hk1 := Nat.div_add_mod k₁ M
      have hk2 := Nat.div_add_mod k₂ M
      rw [h1, h2] at hk1
      omega
    · rintro ⟨i, r⟩ hir
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hir
      refine ⟨i * M + r, Finset.mem_range.mpr ?_, ?_⟩
      · nlinarith
      · ext
        · dsimp only
          rw [mul_comm i M, Nat.mul_add_div hM, Nat.div_eq_of_lt hir.2, add_zero]
        · dsimp only
          rw [mul_comm i M, Nat.mul_add_mod, Nat.mod_eq_of_lt hir.2]
    · intro k _
      have hkm : k / M * M + k % M = k := by rw [mul_comm]; exact Nat.div_add_mod k M
      have hkm1 : k / M * M + (k % M + 1) = k + 1 := by omega
      simp only [hkm, hkm1]
  rw [hsplit]
  unfold gridSum
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiN : i < N := Finset.mem_range.mp hi
  let s₀ : ℝ := (i : ℝ) / N
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hiN.le)⟩
  have hmem : ∀ r ≤ M, (((i * M + r : ℕ) : ℝ) / (N * M : ℕ)) ∈ Icc (0 : ℝ) 1 := by
    intro r hr
    refine ⟨by positivity, (div_le_one hNMpos).mpr ?_⟩
    exact_mod_cast (show i * M + r ≤ N * M by nlinarith)
  have hclose : ∀ r ≤ M, |argStep (γ s₀) (γ (((i * M + r : ℕ) : ℝ) / (N * M : ℕ)))| < Real.pi / 4 := by
    intro r hr
    have hdiff : |s₀ - (((i * M + r : ℕ) : ℝ) / (N * M : ℕ))| ≤ 1 / (N : ℝ) := by
      have heq : s₀ - (((i * M + r : ℕ) : ℝ) / (N * M : ℕ)) = -((r : ℝ) / ((N : ℝ) * (M : ℝ))) := by
        simp only [s₀, Nat.cast_add, Nat.cast_mul]; field_simp [hNpos.ne', hMpos.ne']; ring
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
      rw [div_le_div_iff₀ (by positivity) hNpos]
      have hrM : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr
      nlinarith
    exact (abs_argStep_lt_pi_div_four (hne s₀ hs₀) (hfine.2 s₀ hs₀ _ (hmem r hr) hdiff)).1
  have hterm : ∀ r ∈ Finset.range M,
      argStep (γ (((i * M + r : ℕ) : ℝ) / (N * M : ℕ)))
              (γ (((i * M + (r + 1) : ℕ) : ℝ) / (N * M : ℕ))) =
      argStep (γ s₀) (γ (((i * M + (r + 1) : ℕ) : ℝ) / (N * M : ℕ))) -
      argStep (γ s₀) (γ (((i * M + r : ℕ) : ℝ) / (N * M : ℕ))) := by
    intro r hr
    have hrM : r < M := Finset.mem_range.mp hr
    exact argStep_triangle (hne _ (hmem r hrM.le)) (hne _ (hmem (r + 1) hrM)) (hne s₀ hs₀)
      (hclose r hrM.le) (hclose (r + 1) hrM)
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun r => argStep (γ s₀) (γ (((i * M + r : ℕ) : ℝ) / (N * M : ℕ)))) M]
  have h0 : (((i * M + 0 : ℕ) : ℝ) / (N * M : ℕ)) = s₀ := by
    simp only [add_zero, Nat.cast_mul, s₀]; field_simp [hNpos.ne', hMpos.ne']
  have h1 : (((i * M + M : ℕ) : ℝ) / (N * M : ℕ)) = (((i + 1 : ℕ) : ℝ) / N) := by
    simp only [Nat.cast_add, Nat.cast_mul]; field_simp [hNpos.ne', hMpos.ne']; ring
  rw [h0, h1, argStep_self (hne s₀ hs₀), sub_zero]

/-- Well-defined total continuous argument change of a nonvanishing continuous path on `[0, 1]`. -/
noncomputable def totalArg (γ : ℝ → ℂ) : ℝ :=
  if h : ∃ N, IsFineN γ N then gridSum γ (Classical.choose h) else 0

lemma totalArg_eq_gridSum {γ : ℝ → ℂ} {N : ℕ} (hfine : IsFineN γ N)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) : totalArg γ = gridSum γ N := by
  have hex : ∃ M, IsFineN γ M := ⟨N, hfine⟩
  simp only [totalArg, dif_pos hex]
  set M := Classical.choose hex
  have hM : IsFineN γ M := Classical.choose_spec hex
  calc gridSum γ M = gridSum γ (M * N) := (gridSum_mul_eq hM hfine.1 hne).symm
    _ = gridSum γ (N * M) := by rw [mul_comm]
    _ = gridSum γ N := gridSum_mul_eq hfine hM.1 hne

lemma totalArg_neg {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) : totalArg (fun t => -γ t) = totalArg γ := by
  obtain ⟨N, hfine⟩ := exists_isFineN hcont hne
  have hfine' : IsFineN (fun t => -γ t) N := by
    refine ⟨hfine.1, fun s hs t ht hst => ?_⟩
    have heq : -γ t - -γ s = -(γ t - γ s) := by ring
    rw [heq, norm_neg, norm_neg]
    exact hfine.2 s hs t ht hst
  have hne' : ∀ t ∈ Icc (0 : ℝ) 1, -γ t ≠ 0 := fun t ht => neg_ne_zero.mpr (hne t ht)
  rw [totalArg_eq_gridSum hfine' hne', totalArg_eq_gridSum hfine hne]
  unfold gridSum
  exact Finset.sum_congr rfl fun i _ => argStep_neg _ _

lemma exp_I_mul_totalArg {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) :
    Complex.exp ((totalArg γ : ℂ) * Complex.I) = (γ 1 / γ 0) / (‖γ 1 / γ 0‖ : ℂ) := by
  obtain ⟨N, hfine⟩ := exists_isFineN hcont hne
  rw [totalArg_eq_gridSum hfine hne]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hfine.1
  have hmem : ∀ m ≤ N, ((m : ℝ) / N) ∈ Icc (0 : ℝ) 1 := fun m hm =>
    ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hm)⟩
  have hind : ∀ m ≤ N,
      Complex.exp (((∑ i ∈ Finset.range m,
          argStep (γ ((i : ℝ) / N)) (γ (((i + 1 : ℕ) : ℝ) / N)) : ℝ) : ℂ) * Complex.I) =
      (γ ((m : ℝ) / N) / γ 0) / (‖γ ((m : ℝ) / N) / γ 0‖ : ℂ) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : γ 0 ≠ 0 := hne 0 (left_mem_Icc.mpr zero_le_one)
      simp [div_self h0]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, Complex.ofReal_add, add_mul, Complex.exp_add, ih (Nat.le_of_succ_le hm)]
      have h0 := hne 0 (left_mem_Icc.mpr zero_le_one)
      have ha := hne _ (hmem m (Nat.le_of_succ_le hm))
      have hb := hne _ (hmem (m + 1) hm)
      rw [exp_I_mul_argStep ha hb]
      have hn0 : (‖γ 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'
      have hna : (‖γ ((m : ℝ) / N)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr ha).ne'
      have hnb : (‖γ (((m + 1 : ℕ) : ℝ) / N)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hb).ne'
      simp only [norm_div, Complex.ofReal_div]
      field_simp [h0, ha, hb, hn0, hna, hnb]
  have hres := hind N le_rfl
  rw [div_self hNpos.ne'] at hres
  exact hres

/-- `totalArg γ` differs from `(γ 1).arg - (γ 0).arg` by an integer multiple of `2π`. -/
lemma exists_int_totalArg_eq_sub_arg {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) :
    ∃ k : ℤ, totalArg γ = (γ 1).arg - (γ 0).arg + 2 * Real.pi * (k : ℝ) := by
  have h0 : γ 0 ≠ 0 := hne 0 (left_mem_Icc.mpr zero_le_one)
  have h1 : γ 1 ≠ 0 := hne 1 (right_mem_Icc.mpr zero_le_one)
  have hexp : Complex.exp (((totalArg γ - ((γ 1).arg - (γ 0).arg) : ℝ) : ℂ) * Complex.I) = 1 := by
    simp only [Complex.ofReal_sub, sub_mul, Complex.exp_sub, exp_I_mul_totalArg hcont hne]
    have he0 : Complex.exp (((γ 0).arg : ℂ) * Complex.I) = γ 0 / (‖γ 0‖ : ℂ) := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'), mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I (γ 0)
    have he1 : Complex.exp (((γ 1).arg : ℂ) * Complex.I) = γ 1 / (‖γ 1‖ : ℂ) := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h1).ne'), mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I (γ 1)
    rw [he0, he1]
    have hn0 : (‖γ 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'
    have hn1 : (‖γ 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h1).ne'
    simp only [norm_div, Complex.ofReal_div]
    field_simp [h0, h1, hn0, hn1]
  rcases Complex.exp_eq_one_iff.mp hexp with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hEq : totalArg γ - ((γ 1).arg - (γ 0).arg) = 2 * Real.pi * (k : ℝ) := by
    have hmul : ((totalArg γ - ((γ 1).arg - (γ 0).arg) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hmul)
  linarith

/-- Half-plane tournament bit of a nonzero complex vector. -/
noncomputable def argBit (z : ℂ) : ℤ := if 0 < z.arg then 1 else 0

lemma arg_neg_eq {z : ℂ} (hz : z ≠ 0) :
    (-z).arg = if 0 < z.arg then z.arg - Real.pi else z.arg + Real.pi := by
  have hmem := Complex.arg_mem_Ioc z
  have hmem' := Complex.arg_mem_Ioc (-z)
  have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
  have hez : Complex.exp ((z.arg : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
    rw [eq_div_iff hnz, mul_comm]; exact Complex.norm_mul_exp_arg_mul_I z
  have henz : Complex.exp (((-z).arg : ℂ) * Complex.I) = (-z) / (‖z‖ : ℂ) := by
    rw [← norm_neg z, eq_div_iff (by simpa using hnz), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I (-z)
  by_cases hpos : 0 < z.arg
  · simp only [if_pos hpos]
    have hlt : |(-z).arg - (z.arg - Real.pi)| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith [hmem.1, hmem.2, hmem'.1, hmem'.2]
    have hexp : Complex.exp ((((-z).arg - (z.arg - Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
      simp only [Complex.ofReal_sub, sub_mul, Complex.exp_sub, henz, hez, Complex.exp_pi_mul_I]
      field_simp [hz, hnz]
    linarith [real_eq_zero_of_exp_eq_one_of_abs_lt hexp hlt]
  · simp only [if_neg hpos]
    have hlt : |(-z).arg - (z.arg + Real.pi)| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith [hmem.1, hmem.2, hmem'.1, hmem'.2]
    have hexp : Complex.exp ((((-z).arg - (z.arg + Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
      simp only [Complex.ofReal_sub, Complex.ofReal_add, sub_mul, add_mul,
        Complex.exp_sub, Complex.exp_add, henz, hez, Complex.exp_pi_mul_I]
      field_simp [hz, hnz]
    linarith [real_eq_zero_of_exp_eq_one_of_abs_lt hexp hlt]

lemma arg_sub_arg_neg {z : ℂ} (hz : z ≠ 0) :
    z.arg - (-z).arg = Real.pi * (2 * (argBit z : ℝ) - 1) ∧ argBit (-z) = 1 - argBit z := by
  have hmem := Complex.arg_mem_Ioc z
  dsimp only [argBit]
  rw [arg_neg_eq hz]
  by_cases hpos : 0 < z.arg
  · have hle : ¬ (0 < z.arg - Real.pi) := by linarith [hmem.2]
    rw [if_pos hpos, if_pos hpos, if_neg hle]
    constructor
    · push_cast; ring
    · norm_num
  · have hgt : 0 < z.arg + Real.pi := by linarith [hmem.1]
    rw [if_neg hpos, if_neg hpos, if_pos hgt]
    constructor
    · push_cast; ring
    · norm_num

/-- Square homotopy on `[0, 1]²` for a continuous nonvanishing map `E : ℝ × ℝ → ℂ`. -/
lemma totalArg_square_homotopy {E : ℝ × ℝ → ℂ}
    (hcont : ContinuousOn E (Icc 0 1 ×ˢ Icc 0 1))
    (hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, E p ≠ 0) :
    totalArg (fun s => E (s, 0)) + totalArg (fun t => E (1, t)) =
    totalArg (fun t => E (0, t)) + totalArg (fun s => E (s, 1)) := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p₀, hp₀, hmin⟩ := hcomp.exists_isMinOn
    ⟨(0, 0), left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩
    (continuous_norm.comp_continuousOn hcont)
  have hm_pos : 0 < ‖E p₀‖ := norm_pos_iff.mpr (hne p₀ hp₀)
  have hunif : UniformContinuousOn E (Icc 0 1 ×ˢ Icc 0 1) :=
    hcomp.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (‖E p₀‖ / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN
    linarith [one_div_pos.mpr hδ_pos]
  have hstep : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      dist p q ≤ 1 / (N : ℝ) → ‖E q - E p‖ < ‖E p‖ / 2 := by
    intro p hp q hq hpq
    have h1 : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
      linarith [(div_lt_iff₀ hδ_pos).mp hN]
    have hlt := hδ q hq p hp (by rw [dist_comm]; exact lt_of_le_of_lt hpq h1)
    rw [dist_eq_norm] at hlt
    have hle : ‖E p₀‖ ≤ ‖E p‖ := hmin hp
    linarith
  have hfine_b : IsFineN (fun s => E (s, 0)) N :=
    ⟨hNpos, fun s hs t ht hst => hstep (s, 0) ⟨hs, left_mem_Icc.mpr zero_le_one⟩
      (t, 0) ⟨ht, left_mem_Icc.mpr zero_le_one⟩ (by simpa [Prod.dist_eq, Real.dist_eq] using hst)⟩
  have hfine_t : IsFineN (fun s => E (s, 1)) N :=
    ⟨hNpos, fun s hs t ht hst => hstep (s, 1) ⟨hs, right_mem_Icc.mpr zero_le_one⟩
      (t, 1) ⟨ht, right_mem_Icc.mpr zero_le_one⟩ (by simpa [Prod.dist_eq, Real.dist_eq] using hst)⟩
  have hfine_l : IsFineN (fun t => E (0, t)) N :=
    ⟨hNpos, fun s hs t ht hst => hstep (0, s) ⟨left_mem_Icc.mpr zero_le_one, hs⟩
      (0, t) ⟨left_mem_Icc.mpr zero_le_one, ht⟩ (by simpa [Prod.dist_eq, Real.dist_eq] using hst)⟩
  have hfine_r : IsFineN (fun t => E (1, t)) N :=
    ⟨hNpos, fun s hs t ht hst => hstep (1, s) ⟨right_mem_Icc.mpr zero_le_one, hs⟩
      (1, t) ⟨right_mem_Icc.mpr zero_le_one, ht⟩ (by simpa [Prod.dist_eq, Real.dist_eq] using hst)⟩
  rw [totalArg_eq_gridSum hfine_b (fun s hs => hne (s, 0) ⟨hs, left_mem_Icc.mpr zero_le_one⟩),
      totalArg_eq_gridSum hfine_r (fun t ht => hne (1, t) ⟨right_mem_Icc.mpr zero_le_one, ht⟩),
      totalArg_eq_gridSum hfine_l (fun t ht => hne (0, t) ⟨left_mem_Icc.mpr zero_le_one, ht⟩),
      totalArg_eq_gridSum hfine_t (fun s hs => hne (s, 1) ⟨hs, right_mem_Icc.mpr zero_le_one⟩)]
  exact grid_argStep_homotopy hNpos hne hstep

/-! #### 2B: Van Kampen Mod-2 Coboundary Obstruction for `K₅` and `K₃,₃` -/

/-- Unordered canonical orientation of a pair of distinct vertices. -/
def symPair {n : ℕ} (x y : Fin n) : Fin n × Fin n :=
  if x < y then (x, y) else (y, x)

lemma symPair_comm {n : ℕ} {x y : Fin n} (hne : x ≠ y) : symPair x y = symPair y x := by
  unfold symPair
  by_cases h : x < y
  · simp [h, not_lt_of_gt h]
  · have h' : y < x := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    simp [h, h']

/-- Core Van Kampen mod-2 obstruction: given a planar drawing of `G`, there exist a
tournament `b` on `Fin n` and winding integers `k` on `(edge, non-incident vertex)` pairs
whose coboundary vanishes mod 2 on every pair of vertex-disjoint edges. -/
lemma planar_vanKampen_coboundary {n : ℕ} {G : SimpleGraph (Fin n)} (hPl : Planar G) :
    ∃ (b : Fin n → Fin n → ZMod 2) (k : (Fin n × Fin n) → Fin n → ZMod 2),
      (∀ x y : Fin n, x ≠ y → b x y + b y x = 1) ∧
      ∀ (e f : Fin n × Fin n),
        e.1 < e.2 → G.Adj e.1 e.2 → f.1 < f.2 → G.Adj f.1 f.2 →
        e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
        b e.1 f.1 + b e.2 f.1 + b e.1 f.2 + b e.2 f.2 +
          k e f.1 + k e f.2 + k f e.1 + k f e.2 = 0 := by
  rcases hPl with ⟨v, p, hv_inj, hp, hp_disj⟩
  let bZ : Fin n → Fin n → ℤ := fun x y => argBit (toC (v x) - toC (v y))
  let b : Fin n → Fin n → ZMod 2 := fun x y => (bZ x y : ZMod 2)
  have htoC_ne : ∀ {x y : Fin n}, x ≠ y → toC (v x) - toC (v y) ≠ 0 := fun hne h =>
    hne (hv_inj (toC_injective (sub_eq_zero.mp h)))
  have hb_tour : ∀ x y : Fin n, x ≠ y → b x y + b y x = 1 := by
    intro x y hxy
    have hneg : toC (v y) - toC (v x) = -(toC (v x) - toC (v y)) := by ring
    have hbit := (arg_sub_arg_neg (htoC_ne hxy)).2
    dsimp only [b, bZ]
    rw [hneg, hbit]
    push_cast
    ring
  -- For each edge e and non-incident vertex z, choose integer kZ(e, z) with A(e, z) = Δarg + 2π kZ
  have hk_ex : ∀ (e : Edge G) (z : Fin n), z ≠ e.val.1 → z ≠ e.val.2 →
      ∃ m : ℤ, totalArg (fun s => toC (p e s) - toC (v z)) =
        (toC (v e.val.2) - toC (v z)).arg - (toC (v e.val.1) - toC (v z)).arg + 2 * Real.pi * (m : ℝ) := by
    intro e z hz1 hz2
    have hcont : ContinuousOn (fun s => toC (p e s) - toC (v z)) (Icc 0 1) :=
      (toC_continuous.comp_continuousOn (hp e).1).sub continuousOn_const
    have hne : ∀ s ∈ Icc (0 : ℝ) 1, toC (p e s) - toC (v z) ≠ 0 := by
      intro s hs h0
      have hpe : p e s = v z := toC_injective (sub_eq_zero.mp h0)
      rcases eq_or_lt_of_le hs.1 with rfl | hlt0
      · rw [(hp e).2.2.1] at hpe; exact hz1 (hv_inj hpe).symm
      · rcases eq_or_lt_of_le hs.2 with rfl | hlt1
        · rw [(hp e).2.2.2.1] at hpe; exact hz2 (hv_inj hpe).symm
        · exact Set.disjoint_left.mp (hp e).2.2.2.2 ⟨s, ⟨hlt0, hlt1⟩, hpe⟩ ⟨z, rfl⟩
    obtain ⟨m, hm⟩ := exists_int_totalArg_eq_sub_arg hcont hne
    rw [(hp e).2.2.1, (hp e).2.2.2.1] at hm
    exact ⟨m, hm⟩
  let kZ : (Fin n × Fin n) → Fin n → ℤ := fun uv z =>
    if h : uv.1 < uv.2 ∧ G.Adj uv.1 uv.2 ∧ z ≠ uv.1 ∧ z ≠ uv.2 then
      Classical.choose (hk_ex ⟨uv, h.1, h.2.1⟩ z h.2.2.1 h.2.2.2)
    else 0
  refine ⟨b, fun uv z => (kZ uv z : ZMod 2), hb_tour, ?_⟩
  intro e f he_lt he_adj hf_lt hf_adj h11 h12 h21 h22
  let e' : Edge G := ⟨e, he_lt, he_adj⟩
  let f' : Edge G := ⟨f, hf_lt, hf_adj⟩
  have hef_ne : e' ≠ f' := fun h => h11 (congr_arg (fun x : Edge G => x.val.1) h)
  -- Homotopy on [0, 1]² for E(s, t) = toC (p e' s) - toC (p f' t)
  let E : ℝ × ℝ → ℂ := fun q => toC (p e' q.1) - toC (p f' q.2)
  have hE_cont : ContinuousOn E (Icc 0 1 ×ˢ Icc 0 1) :=
    ((toC_continuous.comp_continuousOn (hp e').1).comp continuousOn_fst (fun q hq => hq.1)).sub
    ((toC_continuous.comp_continuousOn (hp f').1).comp continuousOn_snd (fun q hq => hq.2))
  have hE_ne : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, E q ≠ 0 := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩ h0
    have hpef : p e' s = p f' t := toC_injective (sub_eq_zero.mp h0)
    by_cases hs0 : s = 0
    · rw [hs0, (hp e').2.2.1] at hpef
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [(hp f').2.2.1] at hpef; exact h11 (hv_inj hpef)
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · rw [(hp f').2.2.2.1] at hpef; exact h12 (hv_inj hpef)
        · exact Set.disjoint_left.mp (hp f').2.2.2.2 ⟨t, ⟨ht0, ht1⟩, hpef.symm⟩ ⟨e.1, rfl⟩
    · by_cases hs1 : s = 1
      · rw [hs1, (hp e').2.2.2.1] at hpef
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [(hp f').2.2.1] at hpef; exact h21 (hv_inj hpef)
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · rw [(hp f').2.2.2.1] at hpef; exact h22 (hv_inj hpef)
          · exact Set.disjoint_left.mp (hp f').2.2.2.2 ⟨t, ⟨ht0, ht1⟩, hpef.symm⟩ ⟨e.2, rfl⟩
      · have hs_oo : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [(hp f').2.2.1] at hpef
          exact Set.disjoint_left.mp (hp e').2.2.2.2 ⟨s, hs_oo, hpef⟩ ⟨f.1, rfl⟩
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · rw [(hp f').2.2.2.1] at hpef
            exact Set.disjoint_left.mp (hp e').2.2.2.2 ⟨s, hs_oo, hpef⟩ ⟨f.2, rfl⟩
          · exact Set.disjoint_left.mp (hp_disj e' f' hef_ne)
              ⟨s, hs_oo, rfl⟩ ⟨t, ⟨ht0, ht1⟩, hpef.symm⟩
  have hhom := totalArg_square_homotopy hE_cont hE_ne
  -- Identify the 4 sides with A(e', f.1), A(f', e.2), A(f', e.1), A(e', f.2)
  have hbot : (fun s => E (s, 0)) = (fun s => toC (p e' s) - toC (v f.1)) := by
    ext s; simp [E, f', (hp f').2.2.1]
  have htop : (fun s => E (s, 1)) = (fun s => toC (p e' s) - toC (v f.2)) := by
    ext s; simp [E, f', (hp f').2.2.2.1]
  have hleft : totalArg (fun t => E (0, t)) = totalArg (fun t => toC (p f' t) - toC (v e.1)) := by
    have heq : (fun t => E (0, t)) = (fun t => -(toC (p f' t) - toC (v e.1))) := by
      ext t; simp [E, e', (hp e').2.2.1]
    rw [heq]
    exact totalArg_neg ((toC_continuous.comp_continuousOn (hp f').1).sub continuousOn_const)
      (fun t ht => neg_ne_zero.mp (by simpa [E, e', (hp e').2.2.1] using hE_ne (0, t) ⟨left_mem_Icc.mpr zero_le_one, ht⟩))
  have hright : totalArg (fun t => E (1, t)) = totalArg (fun t => toC (p f' t) - toC (v e.2)) := by
    have heq : (fun t => E (1, t)) = (fun t => -(toC (p f' t) - toC (v e.2))) := by
      ext t; simp [E, e', (hp e').2.2.2.1]
    rw [heq]
    exact totalArg_neg ((toC_continuous.comp_continuousOn (hp f').1).sub continuousOn_const)
      (fun t ht => neg_ne_zero.mp (by simpa [E, e', (hp e').2.2.2.1] using hE_ne (1, t) ⟨right_mem_Icc.mpr zero_le_one, ht⟩))
  rw [hbot, htop, hleft, hright] at hhom
  -- Expand each side using kZ
  have hk_ef1 : totalArg (fun s => toC (p e' s) - toC (v f.1)) =
      (toC (v e.2) - toC (v f.1)).arg - (toC (v e.1) - toC (v f.1)).arg + 2 * Real.pi * (kZ e f.1 : ℝ) := by
    have hcond : e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ f.1 ≠ e.1 ∧ f.1 ≠ e.2 := ⟨he_lt, he_adj, h11.symm, h21.symm⟩
    simp only [kZ, dif_pos hcond]
    exact Classical.choose_spec (hk_ex e' f.1 h11.symm h21.symm)
  have hk_ef2 : totalArg (fun s => toC (p e' s) - toC (v f.2)) =
      (toC (v e.2) - toC (v f.2)).arg - (toC (v e.1) - toC (v f.2)).arg + 2 * Real.pi * (kZ e f.2 : ℝ) := by
    have hcond : e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ f.2 ≠ e.1 ∧ f.2 ≠ e.2 := ⟨he_lt, he_adj, h12.symm, h22.symm⟩
    simp only [kZ, dif_pos hcond]
    exact Classical.choose_spec (hk_ex e' f.2 h12.symm h22.symm)
  have hk_fe1 : totalArg (fun t => toC (p f' t) - toC (v e.1)) =
      (toC (v f.2) - toC (v e.1)).arg - (toC (v f.1) - toC (v e.1)).arg + 2 * Real.pi * (kZ f e.1 : ℝ) := by
    have hcond : f.1 < f.2 ∧ G.Adj f.1 f.2 ∧ e.1 ≠ f.1 ∧ e.1 ≠ f.2 := ⟨hf_lt, hf_adj, h11, h12⟩
    simp only [kZ, dif_pos hcond]
    exact Classical.choose_spec (hk_ex f' e.1 h11 h12)
  have hk_fe2 : totalArg (fun t => toC (p f' t) - toC (v e.2)) =
      (toC (v f.2) - toC (v e.2)).arg - (toC (v f.1) - toC (v e.2)).arg + 2 * Real.pi * (kZ f e.2 : ℝ) := by
    have hcond : f.1 < f.2 ∧ G.Adj f.1 f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := ⟨hf_lt, hf_adj, h21, h22⟩
    simp only [kZ, dif_pos hcond]
    exact Classical.choose_spec (hk_ex f' e.2 h21 h22)
  rw [hk_ef1, hk_ef2, hk_fe1, hk_fe2] at hhom
  -- Rewrite the 4 antisymmetric arg differences via arg_sub_arg_neg
  have ha11 := (arg_sub_arg_neg (htoC_ne h11)).1
  have ha21 := (arg_sub_arg_neg (htoC_ne h21)).1
  have ha12 := (arg_sub_arg_neg (htoC_ne h12)).1
  have ha22 := (arg_sub_arg_neg (htoC_ne h22)).1
  have hneg11 : -(toC (v e.1) - toC (v f.1)) = toC (v f.1) - toC (v e.1) := by ring
  have hneg21 : -(toC (v e.2) - toC (v f.1)) = toC (v f.1) - toC (v e.2) := by ring
  have hneg12 : -(toC (v e.1) - toC (v f.2)) = toC (v f.2) - toC (v e.1) := by ring
  have hneg22 : -(toC (v e.2) - toC (v f.2)) = toC (v f.2) - toC (v e.2) := by ring
  rw [hneg11] at ha11; rw [hneg21] at ha21; rw [hneg12] at ha12; rw [hneg22] at ha22
  have hZ_real : (2 * Real.pi) *
      ((-bZ e.1 f.1 + bZ e.2 f.1 + bZ e.1 f.2 - bZ e.2 f.2 +
        kZ e f.1 - kZ e f.2 - kZ f e.1 + kZ f e.2 : ℤ) : ℝ) = 0 := by
    push_cast
    dsimp only [bZ]
    linarith [hhom, ha11, ha21, ha12, ha22]
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hZ : (-bZ e.1 f.1 + bZ e.2 f.1 + bZ e.1 f.2 - bZ e.2 f.2 +
      kZ e f.1 - kZ e f.2 - kZ f e.1 + kZ f e.2 : ℤ) = 0 := by
    exact_mod_cast (mul_eq_zero.mp hZ_real).resolve_left h2pi_ne
  have hmod := congr_arg (fun z : ℤ => (z : ZMod 2)) hZ
  simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_zero] at hmod
  -- In ZMod 2, -x = x, so all signs become +
  have hneg2 : ∀ z : ZMod 2, -z = z := fun z => by fin_cases z <;> rfl
  have hsub2 : ∀ x y : ZMod 2, x - y = x + y := fun x y => by rw [sub_eq_add_neg, hneg2]
  simp only [hneg2, hsub2] at hmod
  dsimp only [b]
  convert hmod using 1

private lemma list_map_sum_eq_zero {α : Type*} (l : List α) (f : α → ZMod 2)
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self, zero_add]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

private lemma list_map_sum_add {α : Type*} (l : List α) (f g : α → ZMod 2) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_map_sum_finset {α ι : Type*} [Fintype ι] (l : List α) (f : α → ι → ZMod 2) :
    (l.map fun x => ∑ i : ι, f x i).sum = ∑ i : ι, (l.map fun x => f x i).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- Generic Van Kampen finite-list parity obstruction: if a concrete list `L` of disjoint
edge pairs in `G` has even incidence on every `(edge, vertex)` pair and every unordered
vertex pair `{x, y}`, yet an odd base crossing sum, then `¬ Planar G`. -/
lemma not_planar_of_vanKampen_list {n : ℕ} {G : SimpleGraph (Fin n)}
    (L : List ((Fin n × Fin n) × (Fin n × Fin n)))
    (hvalid : ∀ p ∈ L,
      p.1.1 < p.1.2 ∧ G.Adj p.1.1 p.1.2 ∧ p.2.1 < p.2.2 ∧ G.Adj p.2.1 p.2.2 ∧
      p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2)
    (hk_even : ∀ (e : Fin n × Fin n) (z : Fin n),
      (L.map (fun p =>
        (if p.1 = e ∧ p.2.1 = z then (1 : ℕ) else 0) +
        (if p.1 = e ∧ p.2.2 = z then 1 else 0) +
        (if p.2 = e ∧ p.1.1 = z then 1 else 0) +
        (if p.2 = e ∧ p.1.2 = z then 1 else 0))).sum % 2 = 0)
    (hd_even : ∀ (x y : Fin n), x < y →
      (L.map (fun p =>
        (if symPair p.1.1 p.2.1 = (x, y) then (1 : ℕ) else 0) +
        (if symPair p.1.2 p.2.1 = (x, y) then 1 else 0) +
        (if symPair p.1.1 p.2.2 = (x, y) then 1 else 0) +
        (if symPair p.1.2 p.2.2 = (x, y) then 1 else 0))).sum % 2 = 0)
    (hbase_odd :
      (L.map (fun p =>
        (if p.1.1 < p.2.1 then (1 : ℕ) else 0) +
        (if p.1.2 < p.2.1 then 1 else 0) +
        (if p.1.1 < p.2.2 then 1 else 0) +
        (if p.1.2 < p.2.2 then 1 else 0))).sum % 2 = 1) :
    ¬ Planar G := by
  intro hPl
  obtain ⟨b, k, hb_tour, hcob⟩ := planar_vanKampen_coboundary hPl
  let b₀ : Fin n → Fin n → ZMod 2 := fun x y => if x < y then 1 else 0
  let d : Fin n → Fin n → ZMod 2 := fun x y => b x y + b₀ x y
  have hz2_add_self : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> rfl
  have hd_symm : ∀ x y : Fin n, x ≠ y → d x y = d (symPair x y).1 (symPair x y).2 := by
    intro x y hne
    unfold symPair
    by_cases hlt : x < y
    · simp [hlt]
    · have hgt : y < x := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      simp only [if_neg hlt]
      have h1 : b x y + b y x = 1 := hb_tour x y hne
      have h2 : b₀ x y + b₀ y x = 1 := by simp [b₀, hlt, hgt]
      have hadd : d x y + d y x = 0 := by
        dsimp only [d]
        calc b x y + b₀ x y + (b y x + b₀ y x)
            = (b x y + b y x) + (b₀ x y + b₀ y x) := by ring
          _ = 1 + 1 := by rw [h1, h2]
          _ = 0 := rfl
      calc d x y = d x y + 0 := (add_zero _).symm
        _ = d x y + (d x y + d y x) := by rw [hadd]
        _ = (d x y + d x y) + d y x := by ring
        _ = 0 + d y x := by rw [hz2_add_self]
        _ = d y x := zero_add _
  have hb_eq : ∀ x y : Fin n, x ≠ y → b x y = b₀ x y + d (symPair x y).1 (symPair x y).2 := by
    intro x y hne
    rw [← hd_symm x y hne]
    dsimp only [d]
    calc b x y = b x y + (b₀ x y + b₀ x y) := by rw [hz2_add_self, add_zero]
      _ = b₀ x y + (b x y + b₀ x y) := by ring
  -- Sum the coboundary relation over L: total is 0
  have hsum_zero : (L.map (fun p =>
      b p.1.1 p.2.1 + b p.1.2 p.2.1 + b p.1.1 p.2.2 + b p.1.2 p.2.2 +
      k p.1 p.2.1 + k p.1 p.2.2 + k p.2 p.1.1 + k p.2 p.1.2)).sum = 0 := by
    refine list_map_sum_eq_zero L _ fun p hp => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hvalid p hp
    exact hcob p.1 p.2 h1 h2 h3 h4 h5 h6 h7 h8
  -- Split the sum into base part + d part + k part
  have hsplit : (L.map (fun p =>
      b p.1.1 p.2.1 + b p.1.2 p.2.1 + b p.1.1 p.2.2 + b p.1.2 p.2.2 +
      k p.1 p.2.1 + k p.1 p.2.2 + k p.2 p.1.1 + k p.2 p.1.2)).sum =
      (L.map (fun p => b₀ p.1.1 p.2.1 + b₀ p.1.2 p.2.1 + b₀ p.1.1 p.2.2 + b₀ p.1.2 p.2.2)).sum +
      (L.map (fun p =>
        d (symPair p.1.1 p.2.1).1 (symPair p.1.1 p.2.1).2 +
        d (symPair p.1.2 p.2.1).1 (symPair p.1.2 p.2.1).2 +
        d (symPair p.1.1 p.2.2).1 (symPair p.1.1 p.2.2).2 +
        d (symPair p.1.2 p.2.2).1 (symPair p.1.2 p.2.2).2)).sum +
      (L.map (fun p => k p.1 p.2.1 + k p.1 p.2.2 + k p.2 p.1.1 + k p.2 p.1.2)).sum := by
    rw [← list_map_sum_add L, ← list_map_sum_add L]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨_, _, _, _, h5, h6, h7, h8⟩ := hvalid p hp
    rw [hb_eq _ _ h5, hb_eq _ _ h7, hb_eq _ _ h6, hb_eq _ _ h8]
    ring
  -- Helper: casting a Nat list sum to ZMod 2
  have hnat_zmod : ∀ (l : List ℕ), l.sum % 2 = 0 → ((l.sum : ℕ) : ZMod 2) = 0 := by
    intro l h0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero h0
  -- Vanishing of k-sum
  have hk_zero : (L.map (fun p => k p.1 p.2.1 + k p.1 p.2.2 + k p.2 p.1.1 + k p.2 p.1.2)).sum = 0 := by
    have hrew : ∀ p : (Fin n × Fin n) × (Fin n × Fin n),
        k p.1 p.2.1 + k p.1 p.2.2 + k p.2 p.1.1 + k p.2 p.1.2 =
        ∑ q : (Fin n × Fin n) × Fin n,
          (((if p.1 = q.1 ∧ p.2.1 = q.2 then (1 : ℕ) else 0) +
            (if p.1 = q.1 ∧ p.2.2 = q.2 then 1 else 0) +
            (if p.2 = q.1 ∧ p.1.1 = q.2 then 1 else 0) +
            (if p.2 = q.1 ∧ p.1.2 = q.2 then 1 else 0) : ℕ) : ZMod 2) * k q.1 q.2 := by
      intro p
      have hterm : ∀ (e : Fin n × Fin n) (z : Fin n),
          k e z = ∑ q : (Fin n × Fin n) × Fin n,
            (if e = q.1 ∧ z = q.2 then (1 : ZMod 2) else 0) * k q.1 q.2 := by
        intro e z
        rw [Finset.sum_eq_single (e, z)]
        · simp
        · intro q _ hq
          have : ¬ (e = q.1 ∧ z = q.2) := fun ⟨h1, h2⟩ => hq (Prod.ext h1.symm h2.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_lhs => rw [hterm p.1 p.2.1, hterm p.1 p.2.2, hterm p.2 p.1.1, hterm p.2 p.1.2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      ring
    simp_rw [hrew]
    rw [list_map_sum_finset]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hmul : ∀ l : List ((Fin n × Fin n) × (Fin n × Fin n)),
        (l.map fun p => (((if p.1 = q.1 ∧ p.2.1 = q.2 then (1 : ℕ) else 0) +
            (if p.1 = q.1 ∧ p.2.2 = q.2 then 1 else 0) +
            (if p.2 = q.1 ∧ p.1.1 = q.2 then 1 else 0) +
            (if p.2 = q.1 ∧ p.1.2 = q.2 then 1 else 0) : ℕ) : ZMod 2) * k q.1 q.2).sum =
        (((l.map fun p =>
            (if p.1 = q.1 ∧ p.2.1 = q.2 then (1 : ℕ) else 0) +
            (if p.1 = q.1 ∧ p.2.2 = q.2 then 1 else 0) +
            (if p.2 = q.1 ∧ p.1.1 = q.2 then 1 else 0) +
            (if p.2 = q.1 ∧ p.1.2 = q.2 then 1 else 0)).sum : ℕ) : ZMod 2) * k q.1 q.2 := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
        push_cast
        ring
    rw [hmul, hnat_zmod _ (hk_even q.1 q.2), zero_mul]
  -- Vanishing of d-sum
  have hd_zero : (L.map (fun p =>
      d (symPair p.1.1 p.2.1).1 (symPair p.1.1 p.2.1).2 +
      d (symPair p.1.2 p.2.1).1 (symPair p.1.2 p.2.1).2 +
      d (symPair p.1.1 p.2.2).1 (symPair p.1.1 p.2.2).2 +
      d (symPair p.1.2 p.2.2).1 (symPair p.1.2 p.2.2).2)).sum = 0 := by
    have hsym_lt : ∀ {x y : Fin n}, x ≠ y → (symPair x y).1 < (symPair x y).2 := by
      intro x y hne
      unfold symPair
      by_cases h : x < y
      · simp [h]
      · simp [h, lt_of_le_of_ne (le_of_not_gt h) hne.symm]
    have hrew : ∀ p ∈ L,
        d (symPair p.1.1 p.2.1).1 (symPair p.1.1 p.2.1).2 +
        d (symPair p.1.2 p.2.1).1 (symPair p.1.2 p.2.1).2 +
        d (symPair p.1.1 p.2.2).1 (symPair p.1.1 p.2.2).2 +
        d (symPair p.1.2 p.2.2).1 (symPair p.1.2 p.2.2).2 =
        ∑ q : {xy : Fin n × Fin n // xy.1 < xy.2},
          (((if symPair p.1.1 p.2.1 = q.1 then (1 : ℕ) else 0) +
            (if symPair p.1.2 p.2.1 = q.1 then 1 else 0) +
            (if symPair p.1.1 p.2.2 = q.1 then 1 else 0) +
            (if symPair p.1.2 p.2.2 = q.1 then 1 else 0) : ℕ) : ZMod 2) * d q.1.1 q.1.2 := by
      intro p hp
      obtain ⟨_, _, _, _, h5, h6, h7, h8⟩ := hvalid p hp
      have hterm : ∀ {x y : Fin n} (hne : x ≠ y),
          d (symPair x y).1 (symPair x y).2 =
          ∑ q : {xy : Fin n × Fin n // xy.1 < xy.2},
            (if symPair x y = q.1 then (1 : ZMod 2) else 0) * d q.1.1 q.1.2 := by
        intro x y hne
        rw [Finset.sum_eq_single ⟨symPair x y, hsym_lt hne⟩]
        · simp
        · intro q _ hq
          have : symPair x y ≠ q.1 := fun h => hq (Subtype.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_lhs => rw [hterm h5, hterm h7, hterm h6, hterm h8]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      ring
    rw [List.map_congr_left hrew, list_map_sum_finset]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hmul : ∀ l : List ((Fin n × Fin n) × (Fin n × Fin n)),
        (l.map fun p => (((if symPair p.1.1 p.2.1 = q.1 then (1 : ℕ) else 0) +
            (if symPair p.1.2 p.2.1 = q.1 then 1 else 0) +
            (if symPair p.1.1 p.2.2 = q.1 then 1 else 0) +
            (if symPair p.1.2 p.2.2 = q.1 then 1 else 0) : ℕ) : ZMod 2) * d q.1.1 q.1.2).sum =
        (((l.map fun p =>
            (if symPair p.1.1 p.2.1 = q.1 then (1 : ℕ) else 0) +
            (if symPair p.1.2 p.2.1 = q.1 then 1 else 0) +
            (if symPair p.1.1 p.2.2 = q.1 then 1 else 0) +
            (if symPair p.1.2 p.2.2 = q.1 then 1 else 0)).sum : ℕ) : ZMod 2) * d q.1.1 q.1.2 := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
        push_cast
        ring
    rw [hmul, hnat_zmod _ (hd_even q.1.1 q.1.2 q.2), zero_mul]
  -- Evaluate base sum = 1 in ZMod 2
  have hbase_one :
      (L.map (fun p => b₀ p.1.1 p.2.1 + b₀ p.1.2 p.2.1 + b₀ p.1.1 p.2.2 + b₀ p.1.2 p.2.2)).sum = 1 := by
    have hcast : ∀ l : List ((Fin n × Fin n) × (Fin n × Fin n)),
        (l.map (fun p => b₀ p.1.1 p.2.1 + b₀ p.1.2 p.2.1 + b₀ p.1.1 p.2.2 + b₀ p.1.2 p.2.2)).sum =
        (((l.map (fun p =>
          (if p.1.1 < p.2.1 then (1 : ℕ) else 0) +
          (if p.1.2 < p.2.1 then 1 else 0) +
          (if p.1.1 < p.2.2 then 1 else 0) +
          (if p.1.2 < p.2.2 then 1 else 0))).sum : ℕ) : ZMod 2) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ih, b₀]
    rw [hcast L]
    have hmod : (((L.map (fun p =>
        (if p.1.1 < p.2.1 then (1 : ℕ) else 0) +
        (if p.1.2 < p.2.1 then 1 else 0) +
        (if p.1.1 < p.2.2 then 1 else 0) +
        (if p.1.2 < p.2.2 then 1 else 0))).sum % 2 : ℕ) : ZMod 2) =
        (((L.map (fun p =>
        (if p.1.1 < p.2.1 then (1 : ℕ) else 0) +
        (if p.1.2 < p.2.1 then 1 else 0) +
        (if p.1.1 < p.2.2 then 1 else 0) +
        (if p.1.2 < p.2.2 then 1 else 0))).sum : ℕ) : ZMod 2) := by
      exact ZMod.natCast_mod _ 2
    rw [← hmod, hbase_odd]
    rfl
  rw [hsplit, hbase_one, hd_zero, hk_zero, add_zero, add_zero] at hsum_zero
  exact one_ne_zero hsum_zero

/-- Explicit list of all 15 unordered vertex-disjoint edge pairs of `K₅`. -/
def pairsK5 : List ((Fin 5 × Fin 5) × (Fin 5 × Fin 5)) :=
  [ ((0,1),(2,3)), ((0,1),(2,4)), ((0,1),(3,4)),
    ((0,2),(1,3)), ((0,2),(1,4)), ((0,2),(3,4)),
    ((0,3),(1,2)), ((0,3),(1,4)), ((0,3),(2,4)),
    ((0,4),(1,2)), ((0,4),(1,3)), ((0,4),(2,3)),
    ((1,2),(3,4)), ((1,3),(2,4)), ((1,4),(2,3)) ]

/-- Explicit list of all 18 unordered vertex-disjoint edge pairs of `K₃,₃`. -/
def pairsK33 : List ((Fin 6 × Fin 6) × (Fin 6 × Fin 6)) :=
  [ ((0,3),(1,4)), ((0,3),(1,5)), ((0,3),(2,4)), ((0,3),(2,5)),
    ((0,4),(1,3)), ((0,4),(1,5)), ((0,4),(2,3)), ((0,4),(2,5)),
    ((0,5),(1,3)), ((0,5),(1,4)), ((0,5),(2,3)), ((0,5),(2,4)),
    ((1,3),(2,4)), ((1,3),(2,5)),
    ((1,4),(2,3)), ((1,4),(2,5)),
    ((1,5),(2,3)), ((1,5),(2,4)) ]

/-- Boolean decidable helper for the Van Kampen `k`-parity check. -/
def checkKEven {n : ℕ} (L : List ((Fin n × Fin n) × (Fin n × Fin n)))
    (e : Fin n × Fin n) (z : Fin n) : Bool :=
  decide ((L.map (fun p =>
    (if p.1 = e ∧ p.2.1 = z then (1 : ℕ) else 0) +
    (if p.1 = e ∧ p.2.2 = z then 1 else 0) +
    (if p.2 = e ∧ p.1.1 = z then 1 else 0) +
    (if p.2 = e ∧ p.1.2 = z then 1 else 0))).sum % 2 = 0)

/-- Boolean decidable helper for the Van Kampen `d`-parity check. -/
def checkDEven {n : ℕ} (L : List ((Fin n × Fin n) × (Fin n × Fin n)))
    (x y : Fin n) : Bool :=
  decide (¬ (x < y) ∨ (L.map (fun p =>
    (if symPair p.1.1 p.2.1 = (x, y) then (1 : ℕ) else 0) +
    (if symPair p.1.2 p.2.1 = (x, y) then 1 else 0) +
    (if symPair p.1.1 p.2.2 = (x, y) then 1 else 0) +
    (if symPair p.1.2 p.2.2 = (x, y) then 1 else 0))).sum % 2 = 0)

/-- `K₅` is not planar (zero-JCT Van Kampen mod-2 coboundary proof). -/
theorem not_planar_K5 : ¬ Planar K5 := by
  refine not_planar_of_vanKampen_list pairsK5 ?_ ?_ ?_ ?_
  · have h : pairsK5.all (fun p =>
        decide (p.1.1 < p.1.2 ∧ p.1.1 ≠ p.1.2 ∧ p.2.1 < p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
          p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2)) = true := by
      decide
    intro p hp
    have := List.all_eq_true.mp h p hp
    simpa [K5] using of_decide_eq_true this
  · have h : (List.finRange 5).all (fun a => (List.finRange 5).all (fun b =>
        (List.finRange 5).all (fun z => checkKEven pairsK5 (a, b) z))) = true := by
      decide
    intro ⟨a, b⟩ z
    have h1 := List.all_eq_true.mp h a (List.mem_finRange a)
    have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
    have h3 := List.all_eq_true.mp h2 z (List.mem_finRange z)
    exact of_decide_eq_true h3
  · have h : (List.finRange 5).all (fun x => (List.finRange 5).all (fun y =>
        checkDEven pairsK5 x y)) = true := by
      decide
    intro x y hxy
    have h1 := List.all_eq_true.mp h x (List.mem_finRange x)
    have h2 := List.all_eq_true.mp h1 y (List.mem_finRange y)
    exact (of_decide_eq_true h2).resolve_left (not_not.mpr hxy)
  · have h : decide ((pairsK5.map (fun p =>
        (if p.1.1 < p.2.1 then (1 : ℕ) else 0) +
        (if p.1.2 < p.2.1 then 1 else 0) +
        (if p.1.1 < p.2.2 then 1 else 0) +
        (if p.1.2 < p.2.2 then 1 else 0))).sum % 2 = 1) = true := by
      decide
    exact of_decide_eq_true h

/-- `K₃,₃` is not planar (zero-JCT Van Kampen mod-2 coboundary proof). -/
theorem not_planar_K33 : ¬ Planar K33 := by
  refine not_planar_of_vanKampen_list pairsK33 ?_ ?_ ?_ ?_
  · have h : pairsK33.all (fun p =>
        decide (p.1.1 < p.1.2 ∧
          ((p.1.1.val < 3 ∧ 3 ≤ p.1.2.val) ∨ (3 ≤ p.1.1.val ∧ p.1.2.val < 3)) ∧
          p.2.1 < p.2.2 ∧
          ((p.2.1.val < 3 ∧ 3 ≤ p.2.2.val) ∨ (3 ≤ p.2.1.val ∧ p.2.2.val < 3)) ∧
          p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2)) = true := by
      decide
    intro p hp
    have := List.all_eq_true.mp h p hp
    simpa [K33] using of_decide_eq_true this
  · have h : (List.finRange 6).all (fun a => (List.finRange 6).all (fun b =>
        (List.finRange 6).all (fun z => checkKEven pairsK33 (a, b) z))) = true := by
      decide
    intro ⟨a, b⟩ z
    have h1 := List.all_eq_true.mp h a (List.mem_finRange a)
    have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
    have h3 := List.all_eq_true.mp h2 z (List.mem_finRange z)
    exact of_decide_eq_true h3
  · have h : (List.finRange 6).all (fun x => (List.finRange 6).all (fun y =>
        checkDEven pairsK33 x y)) = true := by
      decide
    intro x y hxy
    have h1 := List.all_eq_true.mp h x (List.mem_finRange x)
    have h2 := List.all_eq_true.mp h1 y (List.mem_finRange y)
    exact (of_decide_eq_true h2).resolve_left (not_not.mpr hxy)
  · have h : decide ((pairsK33.map (fun p =>
        (if p.1.1 < p.2.1 then (1 : ℕ) else 0) +
        (if p.1.2 < p.2.1 then 1 else 0) +
        (if p.1.1 < p.2.2 then 1 else 0) +
        (if p.1.2 < p.2.2 then 1 else 0))).sum % 2 = 1) = true := by
      decide
    exact of_decide_eq_true h

/-! #### 2C: Topological Minors Preserve `Planar` (`planar_of_subdiv`) -/

/-- Concatenate two arcs `f, g : ℝ → Point` on `[0, 1]` meeting at `f 1 = g 0`. -/
noncomputable def concatArc (f g : ℝ → Point) (t : ℝ) : Point :=
  if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)

lemma concatArc_zero (f g : ℝ → Point) : concatArc f g 0 = f 0 := by
  simp [concatArc]

lemma concatArc_one (f g : ℝ → Point) : concatArc f g 1 = g 1 := by
  unfold concatArc
  rw [if_neg (by norm_num)]
  norm_num

lemma concatArc_continuousOn {f g : ℝ → Point} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hjoin : f 1 = g 0) :
    ContinuousOn (concatArc f g) (Icc 0 1) := by
  have h1 : ContinuousOn (concatArc f g) (Icc 0 (1 / 2)) := by
    have hcont : ContinuousOn (fun t : ℝ => f (2 * t)) (Icc 0 (1 / 2)) :=
      hf.comp (continuousOn_const.mul continuousOn_id) fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine hcont.congr fun t ht => ?_
    unfold concatArc
    rw [if_pos ht.2]
  have h2 : ContinuousOn (concatArc f g) (Icc (1 / 2) 1) := by
    have hcont : ContinuousOn (fun t : ℝ => g (2 * t - 1)) (Icc (1 / 2) 1) :=
      hg.comp ((continuousOn_const.mul continuousOn_id).sub continuousOn_const) fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine hcont.congr fun t ht => ?_
    unfold concatArc
    split_ifs with hle
    · have hhalf : t = 1 / 2 := le_antisymm hle ht.1
      rw [hhalf]; norm_num; exact hjoin
    · rfl
  have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
    ext t; simp only [mem_Icc, mem_union]; constructor
    · intro ⟨h0, h1⟩
      rcases le_total t (1 / 2) with hle | hge
      · exact Or.inl ⟨h0, hle⟩
      · exact Or.inr ⟨hge, h1⟩
    · rintro (⟨h0, hle⟩ | ⟨hge, h1⟩) <;> constructor <;> linarith
  rw [hunion]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

lemma concatArc_image_Ioo {f g : ℝ → Point} :
    concatArc f g '' Ioo 0 1 = (f '' Ioo 0 1) ∪ {f 1} ∪ (g '' Ioo 0 1) := by
  ext y; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    unfold concatArc
    rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
    · rw [if_pos hlt.le]
      exact Or.inl (Or.inl ⟨2 * t, ⟨by linarith, by linarith⟩, rfl⟩)
    · rw [if_pos le_rfl]; norm_num
    · rw [if_neg (not_le_of_gt hgt)]
      exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ((⟨s, ⟨hs0, hs1⟩, rfl⟩ | rfl) | ⟨s, ⟨hs0, hs1⟩, rfl⟩)
    · refine ⟨s / 2, ⟨by linarith, by linarith⟩, ?_⟩
      unfold concatArc; rw [if_pos (by linarith)]; ring_nf
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      unfold concatArc; rw [if_pos le_rfl]; norm_num
    · refine ⟨(s + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      unfold concatArc; rw [if_neg (by linarith)]; ring_nf

lemma concatArc_injOn {f g : ℝ → Point} (hf : InjOn f (Icc 0 1)) (hg : InjOn g (Icc 0 1))
    (hjoin : f 1 = g 0)
    (hdisj : Disjoint (f '' Ico 0 1) (g '' Icc 0 1)) :
    InjOn (concatArc f g) (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  unfold concatArc at heq
  by_cases h1 : t₁ ≤ 1 / 2 <;> by_cases h2 : t₂ ≤ 1 / 2
  · simp only [if_pos h1, if_pos h2] at heq
    have := hf ⟨by linarith [ht₁.1], by linarith⟩ ⟨by linarith [ht₂.1], by linarith⟩ heq
    linarith
  · simp only [if_pos h1, if_neg h2] at heq
    rcases eq_or_lt_of_le h1 with rfl | h1lt
    · norm_num at heq
      rw [hjoin] at heq
      have := hg ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith [ht₂.2]⟩ heq
      linarith
    · exfalso
      exact Set.disjoint_left.mp hdisj
        ⟨2 * t₁, ⟨by linarith [ht₁.1], by linarith⟩, rfl⟩
        ⟨2 * t₂ - 1, ⟨by linarith, by linarith [ht₂.2]⟩, heq.symm⟩
  · simp only [if_neg h1, if_pos h2] at heq
    rcases eq_or_lt_of_le h2 with rfl | h2lt
    · norm_num at heq
      rw [hjoin] at heq
      have := hg ⟨by linarith, by linarith [ht₁.2]⟩ ⟨le_rfl, zero_le_one⟩ heq
      linarith
    · exfalso
      exact Set.disjoint_left.mp hdisj
        ⟨2 * t₂, ⟨by linarith [ht₂.1], by linarith⟩, rfl⟩
        ⟨2 * t₁ - 1, ⟨by linarith, by linarith [ht₁.2]⟩, heq⟩
  · simp only [if_neg h1, if_neg h2] at heq
    have := hg ⟨by linarith, by linarith [ht₁.2]⟩ ⟨by linarith, by linarith [ht₂.2]⟩ heq
    linarith

/-- Oriented arc along an edge of `G` from `u` to `w` in a planar drawing `(v, p)`. -/
noncomputable def orientedArc {n : ℕ} {G : SimpleGraph (Fin n)} (p : Edge G → ℝ → Point)
    {u w : Fin n} (h : G.Adj u w) (t : ℝ) : Point :=
  if u < w then p (mkEdge h) t else p (mkEdge h) (1 - t)

lemma orientedArc_props {n : ℕ} {G : SimpleGraph (Fin n)}
    {v : Fin n → Point} {p : Edge G → ℝ → Point}
    (hp : ∀ e, ContinuousOn (p e) (Icc 0 1) ∧ InjOn (p e) (Icc 0 1) ∧
      p e 0 = v e.val.1 ∧ p e 1 = v e.val.2 ∧ Disjoint (p e '' Ioo 0 1) (range v))
    {u w : Fin n} (h : G.Adj u w) :
    ContinuousOn (orientedArc p h) (Icc 0 1) ∧
    InjOn (orientedArc p h) (Icc 0 1) ∧
    orientedArc p h 0 = v u ∧
    orientedArc p h 1 = v w ∧
    orientedArc p h '' Ioo 0 1 = p (mkEdge h) '' Ioo 0 1 := by
  unfold orientedArc
  by_cases hlt : u < w
  · simp only [if_pos hlt]
    have h1 : (mkEdge h).val.1 = u := by simp [mkEdge, hlt]
    have h2 : (mkEdge h).val.2 = w := by simp [mkEdge, hlt]
    exact ⟨(hp _).1, (hp _).2.1, by rw [(hp _).2.2.1, h1], by rw [(hp _).2.2.2.1, h2], trivial⟩
  · simp only [if_neg hlt]
    have h1 : (mkEdge h).val.1 = w := by simp [mkEdge, hlt]
    have h2 : (mkEdge h).val.2 = u := by simp [mkEdge, hlt]
    refine ⟨(hp _).1.comp (continuousOn_const.sub continuousOn_id) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩),
      fun t₁ ht₁ t₂ ht₂ heq => by
        have := (hp _).2.1 ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
          ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ heq
        linarith,
      by norm_num; rw [(hp _).2.2.2.1, h2],
      by norm_num; rw [(hp _).2.2.1, h1],
      ?_⟩
    ext y; constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨1 - t, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨1 - s, ⟨by linarith, by linarith⟩, by ring_nf⟩

/-- Build a continuous injective arc along any simple path `l` of length `≥ 2` in a planar drawing,
together with an exact characterization of its open image `Ioo 0 1`. -/
lemma path_arc_exists {n : ℕ} {G : SimpleGraph (Fin n)}
    {v : Fin n → Point} {p : Edge G → ℝ → Point}
    (hv_inj : Function.Injective v)
    (hp : ∀ e, ContinuousOn (p e) (Icc 0 1) ∧ InjOn (p e) (Icc 0 1) ∧
      p e 0 = v e.val.1 ∧ p e 1 = v e.val.2 ∧ Disjoint (p e '' Ioo 0 1) (range v))
    (hp_disj : ∀ e f, e ≠ f → Disjoint (p e '' Ioo 0 1) (p f '' Ioo 0 1)) :
    ∀ (l : List (Fin n)) (a b : Fin n),
      l.IsChain G.Adj → l.Nodup → l.head? = some a → l.getLast? = some b → a ≠ b →
      ∃ q : ℝ → Point,
        ContinuousOn q (Icc 0 1) ∧ InjOn q (Icc 0 1) ∧
        q 0 = v a ∧ q 1 = v b ∧
        ∀ y : Point, y ∈ q '' Ioo 0 1 ↔
          (∃ u w, ∃ h : G.Adj u w, (u, w) ∈ l.zip l.tail ∧ y ∈ p (mkEdge h) '' Ioo 0 1) ∨
          (∃ w ∈ l.tail.dropLast, y = v w) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ hh; simp at hh
  | cons u t ih =>
    intro a b hch hnd hh hl hne
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil =>
      simp at hl
      exact absurd hl hne
    | cons w r =>
      cases r with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq,
          List.isChain_cons_cons] at hl hch
        subst hl
        refine ⟨orientedArc p hch.1, ?_⟩
        obtain ⟨hc, hi, h0, h1, himg⟩ := orientedArc_props hp hch.1
        refine ⟨hc, hi, h0, h1, fun y => ?_⟩
        rw [himg]
        simp only [List.tail_cons, List.dropLast_singleton, List.not_mem_nil, false_and,
          exists_false, or_false, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton,
          Prod.mk.injEq]
        constructor
        · intro hy; exact ⟨u, w, hch.1, ⟨rfl, rfl⟩, hy⟩
        · rintro ⟨u', w', h', ⟨rfl, rfl⟩, hy⟩; exact hy
      | cons c rest =>
        rw [List.isChain_cons_cons] at hch
        have hnd_tail : (w :: c :: rest).Nodup := (List.nodup_cons.mp hnd).2
        have hu_notin : u ∉ w :: c :: rest := (List.nodup_cons.mp hnd).1
        have hl' : (w :: c :: rest).getLast? = some b := by
          simpa [List.getLast?_cons_cons] using hl
        have hwb_ne : w ≠ b := by
          intro hwb
          have hl'' : (c :: rest).getLast? = some b := by
            simpa [List.getLast?_cons_cons] using hl'
          have hb_mem : b ∈ c :: rest := List.mem_of_getLast? hl''
          exact (List.nodup_cons.mp hnd_tail).1 (hwb ▸ hb_mem)
        obtain ⟨q₂, hq₂_c, hq₂_i, hq₂_0, hq₂_1, hq₂_img⟩ :=
          ih w b hch.2 hnd_tail rfl hl' hwb_ne
        obtain ⟨hq₁_c, hq₁_i, hq₁_0, hq₁_1, hq₁_img⟩ := orientedArc_props hp hch.1
        set q₁ := orientedArc p hch.1
        -- Show q₁ '' Ico 0 1 is disjoint from q₂ '' Icc 0 1
        have hdisj12 : Disjoint (q₁ '' Ico 0 1) (q₂ '' Icc 0 1) := by
          rw [Set.disjoint_left]
          rintro y ⟨s, ⟨hs0, hs1⟩, rfl⟩ ⟨t, ⟨ht0, ht1⟩, hy2⟩
          -- Case s = 0: q₁ 0 = v u
          rcases eq_or_lt_of_le hs0 with rfl | hs_pos
          · rw [hq₁_0] at hy2
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · rw [hq₂_0] at hy2
              exact hu_notin (hv_inj hy2.symm ▸ List.mem_cons_self)
            · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
              · rw [hq₂_1] at hy2
                have hb_mem : b ∈ w :: c :: rest := List.mem_of_getLast? hl'
                exact hu_notin (hv_inj hy2.symm ▸ hb_mem)
              · rcases (hq₂_img (v u)).mp ⟨t, ⟨ht_pos, ht_lt⟩, hy2⟩ with
                  ⟨x, z, hxz, _, hy_e⟩ | ⟨m, hm, hvu⟩
                · exact Set.disjoint_left.mp (hp _).2.2.2.2 hy_e ⟨u, rfl⟩
                · exact hu_notin (hv_inj hvu ▸ List.mem_of_mem_tail (List.dropLast_subset _ hm))
          · -- Case 0 < s < 1: q₁ s ∈ p (mkEdge hch.1) '' Ioo 0 1
            have hy1 : q₁ s ∈ p (mkEdge hch.1) '' Ioo 0 1 := by
              rw [← hq₁_img]; exact ⟨s, ⟨hs_pos, hs1⟩, rfl⟩
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · rw [hq₂_0] at hy2
              exact Set.disjoint_left.mp (hp _).2.2.2.2 hy1 ⟨w, hy2⟩
            · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
              · rw [hq₂_1] at hy2
                exact Set.disjoint_left.mp (hp _).2.2.2.2 hy1 ⟨b, hy2⟩
              · rcases (hq₂_img (q₁ s)).mp ⟨t, ⟨ht_pos, ht_lt⟩, hy2⟩ with
                  ⟨x, z, hxz, hpair, hy_e⟩ | ⟨m, _, hvm⟩
                · have he_ne : mkEdge hch.1 ≠ mkEdge hxz := by
                    intro heq
                    have hu_end : u = (mkEdge hxz).val.1 ∨ u = (mkEdge hxz).val.2 := by
                      rw [← heq]; unfold mkEdge; split_ifs <;> simp
                    have huxz : u = x ∨ u = z := by
                      unfold mkEdge at hu_end; split_ifs at hu_end <;> tauto
                    obtain ⟨_, hx_mem, hz_mem⟩ := mem_of_isChain_adj_pair hch.2 hpair
                    rcases huxz with rfl | rfl
                    · exact hu_notin hx_mem
                    · exact hu_notin hz_mem
                  exact Set.disjoint_left.mp (hp_disj _ _ he_ne) hy1 hy_e
                · exact Set.disjoint_left.mp (hp _).2.2.2.2 hy1 ⟨m, hvm.symm⟩
        refine ⟨concatArc q₁ q₂,
          concatArc_continuousOn hq₁_c hq₂_c (hq₁_1.trans hq₂_0.symm),
          concatArc_injOn hq₁_i hq₂_i (hq₁_1.trans hq₂_0.symm) hdisj12,
          by rw [concatArc_zero, hq₁_0],
          by rw [concatArc_one, hq₂_1],
          fun y => ?_⟩
        rw [concatArc_image_Ioo, hq₁_img, hq₁_1]
        simp only [mem_union, mem_singleton_iff, hq₂_img, List.tail_cons,
          List.dropLast_cons_of_ne_nil (List.cons_ne_nil c rest), List.mem_cons,
          List.zip_cons_cons, Prod.mk.injEq]
        constructor
        · rintro ((hy1 | rfl) | (⟨x, z, hxz, hpair, hy2⟩ | ⟨m, hm, rfl⟩))
          · exact Or.inl ⟨u, w, hch.1, Or.inl ⟨rfl, rfl⟩, hy1⟩
          · exact Or.inr ⟨w, Or.inl rfl, rfl⟩
          · exact Or.inl ⟨x, z, hxz, Or.inr hpair, hy2⟩
          · exact Or.inr ⟨m, Or.inr hm, rfl⟩
        · rintro (⟨x, z, hxz, ⟨rfl, rfl⟩ | hpair, hy⟩ | ⟨m, rfl | hm, rfl⟩)
          · exact Or.inl (Or.inl hy)
          · exact Or.inr (Or.inl ⟨x, z, hxz, hpair, hy⟩)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inr ⟨m, hm, rfl⟩)

/-- Planarity is hereditary under topological minors (`IsSubdiv H G`). -/
theorem planar_of_subdiv {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (hsub : IsSubdiv H G) (hPl : Planar G) : Planar H := by
  rcases hsub with ⟨φ, P, hP, hmid_out, hmid_disj⟩
  rcases hPl with ⟨vG, pG, hvG_inj, hpG, hpG_disj⟩
  have harc : ∀ e : Edge H, ∃ q : ℝ → Point,
      ContinuousOn q (Icc 0 1) ∧ InjOn q (Icc 0 1) ∧
      q 0 = vG (φ e.val.1) ∧ q 1 = vG (φ e.val.2) ∧
      ∀ y : Point, y ∈ q '' Ioo 0 1 ↔
        (∃ u w, ∃ h : G.Adj u w, (u, w) ∈ (P e).zip (P e).tail ∧ y ∈ pG (mkEdge h) '' Ioo 0 1) ∨
        (∃ w ∈ (P e).tail.dropLast, y = vG w) := fun e =>
    path_arc_exists hvG_inj hpG hpG_disj (P e) (φ e.val.1) (φ e.val.2)
      (hP e).1 (hP e).2.1 (hP e).2.2.1 (hP e).2.2.2 (fun h => H.ne_of_adj e.2.2 (φ.injective h))
  choose pH hpH_c hpH_i hpH_0 hpH_1 hpH_img using harc
  refine ⟨fun a => vG (φ a), pH, hvG_inj.comp φ.injective, ?_, ?_⟩
  · intro e
    refine ⟨hpH_c e, hpH_i e, hpH_0 e, hpH_1 e, ?_⟩
    rw [Set.disjoint_left]
    rintro y hy ⟨a, rfl⟩
    rcases (hpH_img e (vG (φ a))).mp hy with ⟨u, w, h, _, hy_e⟩ | ⟨w, hw, hEq⟩
    · exact Set.disjoint_left.mp (hpG _).2.2.2.2 hy_e ⟨φ a, rfl⟩
    · exact hmid_out e w hw ⟨a, hvG_inj hEq⟩
  · intro e₁ e₂ hne
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rcases (hpH_img e₁ y).mp hy1 with ⟨u₁, w₁, h₁, hpair1, hy_e1⟩ | ⟨w₁, hw₁, rfl⟩
    · rcases (hpH_img e₂ y).mp hy2 with ⟨u₂, w₂, h₂, hpair2, hy_e2⟩ | ⟨w₂, _, rfl⟩
      · have he_ne : mkEdge h₁ ≠ mkEdge h₂ := by
          intro heq
          -- Endpoints {u₁, w₁} = {u₂, w₂}
          have hmem1 := mem_of_isChain_adj_pair (hP e₁).1 hpair1
          have hmem2 := mem_of_isChain_adj_pair (hP e₂).1 hpair2
          have hpair_eq : (u₁ = u₂ ∧ w₁ = w₂) ∨ (u₁ = w₂ ∧ w₁ = u₂) := by
            have hv := congr_arg Subtype.val heq
            unfold mkEdge at hv
            split_ifs at hv <;> simp only [Prod.mk.injEq] at hv <;> tauto
          -- Neither u₁ nor w₁ can be internal to P e₁
          have hnot_mid1 : ∀ x, x ∈ P e₁ → x ∈ P e₂ → x ∉ (P e₁).tail.dropLast := by
            intro x _ hx2 hmid1
            rcases mem_list_eq_head_or_last_or_mid (hP e₂).2.2.1 (hP e₂).2.2.2 hx2 with rfl | rfl | hmid2
            · exact hmid_out e₁ _ hmid1 ⟨e₂.val.1, rfl⟩
            · exact hmid_out e₁ _ hmid1 ⟨e₂.val.2, rfl⟩
            · exact Finset.disjoint_left.mp (hmid_disj e₁ e₂ hne)
                (List.mem_toFinset.mpr hmid1) (List.mem_toFinset.mpr hmid2)
          have hu1_in2 : u₁ ∈ P e₂ := by rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hmem2.2.1; exact hmem2.2.2
          have hw1_in2 : w₁ ∈ P e₂ := by rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hmem2.2.2; exact hmem2.2.1
          have hu1_end1 : u₁ = φ e₁.val.1 ∨ u₁ = φ e₁.val.2 := by
            rcases mem_list_eq_head_or_last_or_mid (hP e₁).2.2.1 (hP e₁).2.2.2 hmem1.2.1 with h | h | hm
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd hm (hnot_mid1 u₁ hmem1.2.1 hu1_in2)
          have hw1_end1 : w₁ = φ e₁.val.1 ∨ w₁ = φ e₁.val.2 := by
            rcases mem_list_eq_head_or_last_or_mid (hP e₁).2.2.1 (hP e₁).2.2.2 hmem1.2.2 with h | h | hm
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd hm (hnot_mid1 w₁ hmem1.2.2 hw1_in2)
          have hu1_end2 : u₁ = φ e₂.val.1 ∨ u₁ = φ e₂.val.2 := by
            rcases mem_list_eq_head_or_last_or_mid (hP e₂).2.2.1 (hP e₂).2.2.2 hu1_in2 with h | h | hm
            · exact Or.inl h
            · exact Or.inr h
            · exfalso
              rcases hu1_end1 with rfl | rfl
              · exact hmid_out e₂ _ hm ⟨e₁.val.1, rfl⟩
              · exact hmid_out e₂ _ hm ⟨e₁.val.2, rfl⟩
          have hw1_end2 : w₁ = φ e₂.val.1 ∨ w₁ = φ e₂.val.2 := by
            rcases mem_list_eq_head_or_last_or_mid (hP e₂).2.2.1 (hP e₂).2.2.2 hw1_in2 with h | h | hm
            · exact Or.inl h
            · exact Or.inr h
            · exfalso
              rcases hw1_end1 with rfl | rfl
              · exact hmid_out e₂ _ hm ⟨e₁.val.1, rfl⟩
              · exact hmid_out e₂ _ hm ⟨e₁.val.2, rfl⟩
          have huw_ne : u₁ ≠ w₁ := G.ne_of_adj h₁
          -- Now both endpoints of e₁ match endpoints of e₂, forcing e₁ = e₂
          have he12 : e₁.val = e₂.val := by
            rcases hu1_end1 with h1a | h1a <;> rcases hw1_end1 with h1b | h1b
            · exact absurd (h1a.trans h1b.symm) huw_ne
            · rcases hu1_end2 with h2a | h2a <;> rcases hw1_end2 with h2b | h2b
              · exact absurd (h2a.trans h2b.symm) huw_ne
              · exact Prod.ext (φ.injective (h1a.symm.trans h2a)) (φ.injective (h1b.symm.trans h2b))
              · exfalso
                have ha := φ.injective (h1a.symm.trans h2a)
                have hb := φ.injective (h1b.symm.trans h2b)
                have := e₁.2.1; rw [ha, hb] at this; exact not_lt_of_gt e₂.2.1 this
              · exact absurd (h2a.trans h2b.symm) huw_ne
            · rcases hu1_end2 with h2a | h2a <;> rcases hw1_end2 with h2b | h2b
              · exact absurd (h2a.trans h2b.symm) huw_ne
              · exfalso
                have ha := φ.injective (h1a.symm.trans h2a)
                have hb := φ.injective (h1b.symm.trans h2b)
                have := e₁.2.1; rw [ha, hb] at this; exact not_lt_of_gt e₂.2.1 this
              · exact Prod.ext (φ.injective (h1b.symm.trans h2b)) (φ.injective (h1a.symm.trans h2a))
              · exact absurd (h2a.trans h2b.symm) huw_ne
            · exact absurd (h1a.trans h1b.symm) huw_ne
          exact hne (Subtype.ext he12)
        exact Set.disjoint_left.mp (hpG_disj _ _ he_ne) hy_e1 hy_e2
      · exact Set.disjoint_left.mp (hpG _).2.2.2.2 hy_e1 ⟨w₂, rfl⟩
    · rcases (hpH_img e₂ (vG w₁)).mp hy2 with ⟨u₂, w₂, h₂, _, hy_e2⟩ | ⟨w₂, hw₂, hEq⟩
      · exact Set.disjoint_left.mp (hpG _).2.2.2.2 hy_e2 ⟨w₁, rfl⟩
      · have hw_eq : w₁ = w₂ := hvG_inj hEq
        exact Finset.disjoint_left.mp (hmid_disj e₁ e₂ hne)
          (List.mem_toFinset.mpr hw₁) (List.mem_toFinset.mpr (hw_eq ▸ hw₂))

/-- Main result of Module 2: Planarity forbids any Kuratowski subdivision. -/
theorem not_hasKuratowski_of_planar {n : ℕ} {G : SimpleGraph (Fin n)} (hPl : Planar G) :
    ¬ HasKuratowski G := by
  rintro (hK5 | hK33)
  · exact not_planar_K5 (planar_of_subdiv hK5 hPl)
  · exact not_planar_K33 (planar_of_subdiv hK33 hPl)


/-! ### Part 3: Bridge from `OMA.S_opg_jones_conjecture.IsPlanar` to `Planar` -/

open SimpleGraph OMA.S_opg_jones_conjecture

lemma planar_of_isPlanar {V : Type} {n : ℕ} (G : SimpleGraph V) (eV : V ≃ Fin n)
    (hP : IsPlanar G) : Planar (G.comap eV.symm) := by
  rcases hP with ⟨pos, arc, hpos_inj, harc_inj, harc_end, harc_v, harc_disj⟩
  let toEdge : Edge (G.comap eV.symm) → G.edgeSet := fun e =>
    ⟨s(eV.symm e.val.1, eV.symm e.val.2), e.2.2⟩
  let p : Edge (G.comap eV.symm) → ℝ → Point := fun e =>
    if arc (toEdge e) 0 = pos (eV.symm e.val.1) then
      fun t => arc (toEdge e) (Set.projIcc (0 : ℝ) 1 zero_le_one t)
    else
      fun t => arc (toEdge e) (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - t))
  refine ⟨pos ∘ eV.symm, p, hpos_inj.comp eV.symm.injective, ?_, ?_⟩
  · intro e
    have hend : s(pos (eV.symm e.val.1), pos (eV.symm e.val.2)) =
        s(arc (toEdge e) 0, arc (toEdge e) 1) := by
      simpa [toEdge] using harc_end (toEdge e)
    have hend_cases := Sym2.eq_iff.mp hend.symm
    by_cases hdir : arc (toEdge e) 0 = pos (eV.symm e.val.1)
    · have h1 : arc (toEdge e) 1 = pos (eV.symm e.val.2) := by
        rcases hend_cases with ⟨_, hb⟩ | ⟨ha, hb⟩
        · exact hb
        · exfalso
          have := hpos_inj (hdir.symm.trans ha)
          exact e.2.1.ne (eV.symm.injective this)
      have hp : p e = fun t => arc (toEdge e) (Set.projIcc (0 : ℝ) 1 zero_le_one t) := by
        simp [p, hdir]
      rw [hp]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact ((arc (toEdge e)).continuous.comp continuous_projIcc).continuousOn
      · intro s hs t ht heq
        have hst := harc_inj (toEdge e) heq
        have hs' : (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = s :=
          congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one hs)
        have ht' : (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t :=
          congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one ht)
        rw [← hs', ← ht', hst]
      · simp [hdir]
      · simp [h1]
      · rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ ⟨w, hw⟩
        have ht' : (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
          rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]; exact ht
        exact harc_v (toEdge e) _ ht' (eV.symm w) hw.symm
    · have hcase2 : arc (toEdge e) 0 = pos (eV.symm e.val.2) ∧
          arc (toEdge e) 1 = pos (eV.symm e.val.1) := by
        rcases hend_cases with ⟨ha, _⟩ | h2
        · exact absurd ha hdir
        · exact h2
      have hp : p e = fun t => arc (toEdge e) (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - t)) := by
        simp [p, hdir]
      rw [hp]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact ((arc (toEdge e)).continuous.comp
          (continuous_projIcc.comp (continuous_const.sub continuous_id))).continuousOn
      · intro s hs t ht heq
        have hst := harc_inj (toEdge e) heq
        have hs1 : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have ht1 : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hs' : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - s) : ℝ) = 1 - s :=
          congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one hs1)
        have ht' : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - t) : ℝ) = 1 - t :=
          congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one ht1)
        have : 1 - s = 1 - t := by rw [← hs', ← ht', hst]
        linarith
      · simp [sub_zero, hcase2.2]
      · simp [sub_self, hcase2.1]
      · rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ ⟨w, hw⟩
        have ht1 : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have ht' : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - t) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
          rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht1)]; exact ht1
        exact harc_v (toEdge e) _ ht' (eV.symm w) hw.symm
  · intro e f hef
    have hgef : toEdge e ≠ toEdge f := by
      intro h
      have hsym : s(eV.symm e.val.1, eV.symm e.val.2) = s(eV.symm f.val.1, eV.symm f.val.2) :=
        congr_arg Subtype.val h
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hef (Subtype.ext (Prod.ext (eV.symm.injective h1) (eV.symm.injective h2)))
      · have he1 := eV.symm.injective h1
        have he2 := eV.symm.injective h2
        have hlt := e.2.1
        rw [he1, he2] at hlt
        exact not_lt_of_gt f.2.1 hlt
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
    have hs1 : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have ht1 : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hs_a : (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]; exact hs
    have hs_b : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - s) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs1)]; exact hs1
    have ht_a : (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]; exact ht
    have ht_b : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - t) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht1)]; exact ht1
    dsimp only [p] at heq
    by_cases h1 : arc (toEdge e) 0 = pos (eV.symm e.val.1) <;>
    by_cases h2 : arc (toEdge f) 0 = pos (eV.symm f.val.1)
    · simp only [h1, h2, ↓reduceIte] at heq
      exact harc_disj (toEdge e) (toEdge f) hgef _ _ hs_a ht_a heq.symm
    · simp only [h1, h2, ↓reduceIte] at heq
      exact harc_disj (toEdge e) (toEdge f) hgef _ _ hs_a ht_b heq.symm
    · simp only [h1, h2, ↓reduceIte] at heq
      exact harc_disj (toEdge e) (toEdge f) hgef _ _ hs_b ht_a heq.symm
    · simp only [h1, h2, ↓reduceIte] at heq
      exact harc_disj (toEdge e) (toEdge f) hgef _ _ hs_b ht_b heq.symm

/-! ### Part 4A: Walk, List, Cycle, and Subdivision Utilities -/

def NoTwoDisjointCycles {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (u₁ u₂ : Fin n) (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂),
    c₁.IsCycle → c₂.IsCycle → ∃ v, v ∈ c₁.support ∧ v ∈ c₂.support

def HasCycleAvoid {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ (u : Fin n) (c : G.Walk u u), c.IsCycle ∧ ∀ v ∈ c.support, v ∉ S

lemma walk_of_chain {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (l : List (Fin n)) (a b : Fin n),
      l.IsChain G.Adj → l.head? = some a → l.getLast? = some b →
      ∃ w : G.Walk a b, w.support = l
  | [], _, _, _, hh, _ => by simp at hh
  | [x], a, b, _, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hh; subst hl
    exact ⟨Walk.nil, rfl⟩
  | x :: y :: t, a, b, hc, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.isChain_cons_cons] at hc
    have hl' : (y :: t).getLast? = some b := by
      simpa [List.getLast?_cons_cons] using hl
    obtain ⟨w, hw⟩ := walk_of_chain (y :: t) y b hc.2 rfl hl'
    exact ⟨Walk.cons hc.1 w, by simp [Walk.support_cons, hw]⟩

lemma chain_reverse {α : Type*} {R : α → α → Prop} (hsym : ∀ {a b}, R a b → R b a)
    {l : List α} (h : l.IsChain R) : l.reverse.IsChain R := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      rw [List.isChain_cons_cons] at h
      have h1 := ih h.2
      rw [List.reverse_cons, List.isChain_append]
      refine ⟨h1, by simp, ?_⟩
      intro x hx y hy
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      subst hy
      have hlast : (b :: r).reverse.getLast? = some b := by
        simp [List.getLast?_reverse]
      rw [hlast] at hx
      simp only [Option.mem_some_iff] at hx
      subst hx
      exact hsym h.1

lemma tail_dropLast_comm {α : Type*} : ∀ l : List α, l.dropLast.tail = l.tail.dropLast
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

lemma tail_dropLast_reverse {α : Type*} (l : List α) :
    l.reverse.tail.dropLast = l.tail.dropLast.reverse := by
  rw [List.tail_reverse, List.dropLast_reverse, tail_dropLast_comm]

lemma head?_reverse_eq_getLast? {α : Type*} (l : List α) :
    l.reverse.head? = l.getLast? := by
  simp [List.head?_reverse]

lemma getLast?_reverse_eq_head? {α : Type*} (l : List α) :
    l.reverse.getLast? = l.head? := by
  simp [List.getLast?_reverse]

lemma list_mem_tail_dropLast_of_mem {α : Type*} {l : List α} {a b x : α}
    (hh : l.head? = some a) (hl : l.getLast? = some b) (hx : x ∈ l)
    (ha : x ≠ a) (hb : x ≠ b) : x ∈ l.tail.dropLast := by
  rcases mem_list_eq_head_or_last_or_mid hh hl hx with rfl | rfl | hm
  · exact absurd rfl ha
  · exact absurd rfl hb
  · exact hm

lemma mem_of_mem_tail_dropLast {α : Type*} {l : List α} {x : α} (h : x ∈ l.tail.dropLast) :
    x ∈ l :=
  List.mem_of_mem_tail (List.mem_of_mem_dropLast h)

lemma mem_edges_imp_zip {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n} :
    ∀ {u v : Fin n} (w : G.Walk u v), s(x, y) ∈ w.edges →
      (x, y) ∈ w.support.zip w.support.tail ∨ (y, x) ∈ w.support.zip w.support.tail
  | _, _, Walk.nil, h => by simp at h
  | u, _, Walk.cons huv w', h => by
    simp only [Walk.edges_cons, List.mem_cons] at h
    rcases h with h1 | h2
    · rcases Sym2.eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · left; subst hx; subst hy
        cases w' <;> simp [Walk.support_cons]
      · right; subst hx; subst hy
        cases w' <;> simp [Walk.support_cons]
    · rcases mem_edges_imp_zip w' h2 with hL | hR
      · left; cases w' <;> simp [Walk.support_cons] at hL ⊢ <;> exact Or.inr hL
      · right; cases w' <;> simp [Walk.support_cons] at hR ⊢ <;> exact Or.inr hR

lemma cycle_of_list {n : ℕ} {G : SimpleGraph (Fin n)} (l : List (Fin n)) (a b : Fin n)
    (hlen : 3 ≤ l.length) (hnd : l.Nodup) (hc : l.IsChain G.Adj)
    (hh : l.head? = some a) (hl : l.getLast? = some b) (hadj : G.Adj b a) :
    ∃ c : G.Walk a a, c.IsCycle ∧ ∀ v, v ∈ c.support ↔ v ∈ l := by
  obtain ⟨w, hw⟩ := walk_of_chain l a b hc hh hl
  refine ⟨w.append (Walk.cons hadj Walk.nil), ?_, ?_⟩
  · have hw_path : w.IsPath := Walk.IsPath.mk' (by rw [hw]; exact hnd)
    have hlen_w : 2 ≤ w.length := by
      have := w.length_support
      rw [hw] at this
      omega
    have hne : w.append (Walk.cons hadj Walk.nil) ≠ Walk.nil := by
      intro h
      have := congr_arg Walk.length h
      simp [Walk.length_append] at this
    have hsup : (w.append (Walk.cons hadj Walk.nil)).support = l ++ [a] := by
      simp [Walk.support_append, hw]
    have hsup_tail : (w.append (Walk.cons hadj Walk.nil)).support.tail.Nodup := by
      rw [hsup]
      cases l with
      | nil => simp at hh
      | cons x t =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        simp only [List.cons_append, List.tail_cons]
        rw [List.nodup_append]
        rw [List.nodup_cons] at hnd
        refine ⟨hnd.2, List.nodup_singleton _, fun z hz w hw => ?_⟩
        simp only [List.mem_singleton] at hw
        subst hw
        exact fun heq => hnd.1 (heq ▸ hz)
    have hcircuit : (w.append (Walk.cons hadj Walk.nil)).IsCircuit := by
      refine ⟨⟨?_⟩, hne⟩
      have htrail : (w.append (Walk.cons hadj Walk.nil)).edges.Nodup := by
        rw [Walk.edges_append]
        simp only [Walk.edges_cons, Walk.edges_nil]
        rw [List.nodup_append]
        refine ⟨hw_path.isTrail.edges_nodup, List.nodup_singleton _, fun e he f hf => ?_⟩
        simp only [List.mem_singleton] at hf
        subst hf
        intro heq
        subst heq
        have hmem_zip : (b, a) ∈ l.zip l.tail ∨ (a, b) ∈ l.zip l.tail := by
          rw [← hw]; exact mem_edges_imp_zip w he
        cases l with
        | nil => simp at hh
        | cons x t =>
          simp only [List.head?_cons, Option.some.injEq] at hh; subst x
          rw [List.nodup_cons] at hnd
          cases t with
          | nil => simp at hlen
          | cons y r =>
            cases r with
            | nil => simp at hlen
            | cons z r' =>
              have hzip1 : ∀ p, p ∈ (a :: y :: z :: r').zip (a :: y :: z :: r').tail ↔
                  p = (a, y) ∨ p ∈ (y :: z :: r').zip (y :: z :: r').tail := by
                intro p; simp [List.tail_cons, List.zip_cons_cons]
              rw [hzip1, hzip1] at hmem_zip
              rcases hmem_zip with (hhead | hrest) | (hhead | hrest)
              · exact G.ne_of_adj hadj (Prod.mk.inj hhead).1
              · have := (mem_of_isChain_adj_pair (List.isChain_cons_cons.mp hc).2 hrest).2.2
                exact hnd.1 this
              · have hyb : y = b := (Prod.mk.inj hhead).2.symm
                subst hyb
                have hbl : y ∈ z :: r' := by
                  have hlast : (a :: y :: z :: r').getLast? = some ((z :: r').getLast (List.cons_ne_nil z r')) := by
                    simp [List.getLast?_eq_some_getLast]
                  rw [hl] at hlast
                  have := Option.some.inj hlast.symm
                  rw [← this]
                  exact List.getLast_mem (List.cons_ne_nil z r')
                exact (List.nodup_cons.mp hnd.2).1 hbl
              · have := (mem_of_isChain_adj_pair (List.isChain_cons_cons.mp hc).2 hrest).2.1
                exact hnd.1 this
      exact htrail
    exact ⟨hcircuit, hsup_tail⟩
  · intro v
    have hsup : (w.append (Walk.cons hadj Walk.nil)).support = l ++ [a] := by
      simp [Walk.support_append, hw]
    rw [hsup, List.mem_append, List.mem_singleton]
    constructor
    · rintro (hv | rfl)
      · exact hv
      · exact List.mem_of_head? hh
    · exact Or.inl

lemma list_of_cycle {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n} {c : G.Walk u u}
    (hc : c.IsCycle) :
    let l := c.support.dropLast
    3 ≤ l.length ∧ l.Nodup ∧ l.IsChain G.Adj ∧ l.head? = some u ∧
    (∃ b, l.getLast? = some b ∧ G.Adj b u) ∧ (∀ v, v ∈ l ↔ v ∈ c.support) := by
  intro l
  have hlen_c : 3 ≤ c.length := hc.three_le_length
  have hlen_sup : c.support.length = c.length + 1 := c.length_support
  have hlen_l : l.length = c.length := by
    simp [l, List.length_dropLast, hlen_sup]
  have hne_sup : c.support ≠ [] := Walk.support_ne_nil c
  have hsup_eq : l ++ [u] = c.support := by
    have h1 := List.dropLast_append_getLast hne_sup
    have h2 : c.support.getLast hne_sup = u := Walk.getLast_support c
    rw [h2] at h1
    exact h1
  have hnd : l.Nodup := by
    have htail : c.support.tail.Nodup := hc.support_nodup
    cases hcs : c.support with
    | nil => exact absurd hcs hne_sup
    | cons x t =>
      have hx : x = u := by
        have := Walk.head_support c
        simp [hcs] at this; exact this
      subst x
      rw [hcs] at htail hsup_eq
      simp only [List.tail_cons] at htail
      have ht_ne : t ≠ [] := by
        intro ht0; subst ht0
        have h1 : [u].length = c.length + 1 := hcs ▸ hlen_sup
        simp only [List.length_cons, List.length_nil] at h1
        omega
      have ht_split : t.dropLast ++ [u] = t := by
        have h1 := List.dropLast_append_getLast ht_ne
        have h2 : t.getLast ht_ne = u := by
          have := Walk.getLast_support c
          simp [hcs, List.getLast_cons ht_ne] at this; exact this
        rw [h2] at h1; exact h1
      have hl_eq : l = u :: t.dropLast := by
        have : (u :: t.dropLast) ++ [u] = u :: t := by simp [ht_split]
        exact List.append_inj_left' (hsup_eq.trans this.symm) rfl
      rw [hl_eq, List.nodup_cons]
      rw [← ht_split, List.nodup_append] at htail
      exact ⟨fun hu => htail.2.2 u hu u (List.mem_singleton_self u) rfl, htail.1⟩
  have hchain_sup : c.support.IsChain G.Adj := Walk.isChain_adj_support c
  have hchain_l : l.IsChain G.Adj := by
    rw [← hsup_eq, List.isChain_append] at hchain_sup
    exact hchain_sup.1
  have hhead : l.head? = some u := by
    cases hl_nil : l with
    | nil => rw [hl_nil] at hlen_l; simp at hlen_l; omega
    | cons x r =>
      have : (x :: r ++ [u]).head? = some u := by
        rw [← hl_nil, hsup_eq]
        exact List.head?_eq_some_head hne_sup ▸ congr_arg some (Walk.head_support c)
      simpa using this
  have hlast : ∃ b, l.getLast? = some b ∧ G.Adj b u := by
    have hl_ne : l ≠ [] := by intro h; rw [h] at hlen_l; simp at hlen_l; omega
    refine ⟨l.getLast hl_ne, List.getLast?_eq_some_getLast hl_ne, ?_⟩
    rw [← hsup_eq, List.isChain_append] at hchain_sup
    exact hchain_sup.2.2 (l.getLast hl_ne) (List.getLast?_eq_some_getLast hl_ne) u rfl
  have hmem : ∀ v, v ∈ l ↔ v ∈ c.support := by
    intro v
    rw [← hsup_eq, List.mem_append, List.mem_singleton]
    constructor
    · exact Or.inl
    · rintro (hv | rfl)
      · exact hv
      · exact List.mem_of_head? hhead
  exact ⟨by omega, hnd, hchain_l, hhead, hlast, hmem⟩

lemma cycle_of_two_paths {n : ℕ} {G : SimpleGraph (Fin n)} (p q : List (Fin n)) (a b : Fin n)
    (hab : a ≠ b)
    (hpc : p.IsChain G.Adj) (hpnd : p.Nodup) (hph : p.head? = some a) (hpl : p.getLast? = some b)
    (hqc : q.IsChain G.Adj) (hqnd : q.Nodup) (hqh : q.head? = some a) (hql : q.getLast? = some b)
    (hdisj : Disjoint p.tail.dropLast.toFinset q.tail.dropLast.toFinset)
    (hlen : 3 ≤ p.length ∨ 3 ≤ q.length) :
    ∃ c : G.Walk a a, c.IsCycle ∧ ∀ v, v ∈ c.support ↔ v ∈ p ∨ v ∈ q := by
  let midq := q.reverse.tail.dropLast
  let l := p ++ midq
  have hmidq_eq : midq = q.tail.dropLast.reverse := tail_dropLast_reverse q
  have hmidq_mem : ∀ v, v ∈ midq ↔ v ∈ q.tail.dropLast := by
    intro v; simp [hmidq_eq]
  have hq_rev_c : q.reverse.IsChain G.Adj := chain_reverse (fun h => h.symm) hqc
  have hq_rev_h : q.reverse.head? = some b := by rw [head?_reverse_eq_getLast?, hql]
  have hq_rev_l : q.reverse.getLast? = some a := by rw [getLast?_reverse_eq_head?, hqh]
  have hq_rev_nd : q.reverse.Nodup := List.nodup_reverse.mpr hqnd
  -- q.reverse starts with b and ends with a, and a ≠ b, so q.reverse = b :: (midq ++ [a])
  have hq_split : q.reverse = b :: (midq ++ [a]) := by
    cases hqr : q.reverse with
    | nil => rw [hqr] at hq_rev_h; simp at hq_rev_h
    | cons x t =>
      rw [hqr] at hq_rev_h hq_rev_l
      simp only [List.head?_cons, Option.some.injEq] at hq_rev_h; subst x
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hq_rev_l
        exact absurd hq_rev_l.symm hab
      | cons y r =>
        have hlast_eq : (y :: r).getLast (List.cons_ne_nil y r) = a := by
          have : (b :: y :: r).getLast? = some ((y :: r).getLast (List.cons_ne_nil y r)) := by
            simp [List.getLast?_eq_some_getLast]
          rw [hq_rev_l] at this; exact Option.some.inj this.symm
        have hsplit := List.dropLast_append_getLast (List.cons_ne_nil y r)
        rw [hlast_eq] at hsplit
        have hmid : midq = (y :: r).dropLast := by simp [midq, hqr]
        rw [hmid, hsplit]
  have hlen_p2 : 2 ≤ p.length := by
    cases p with
    | nil => simp at hph
    | cons x t =>
      cases t with
      | nil => simp at hph hpl; exact absurd (hph.symm.trans hpl) hab
      | cons y r => simp
  have hlen_q2 : 2 ≤ q.length := by
    cases q with
    | nil => simp at hqh
    | cons x t =>
      cases t with
      | nil => simp at hqh hql; exact absurd (hqh.symm.trans hql) hab
      | cons y r => simp
  have hlen_midq : midq.length = q.length - 2 := by
    have := congr_arg List.length hq_split
    simp only [List.length_reverse, List.length_cons, List.length_append, List.length_nil] at this
    omega
  have hlen_l : 3 ≤ l.length := by
    simp only [l, List.length_append, hlen_midq]
    omega
  have hnd_l : l.Nodup := by
    rw [List.nodup_append]
    have hnd_midq : midq.Nodup := by
      rw [hq_split, List.nodup_cons, List.nodup_append] at hq_rev_nd
      exact hq_rev_nd.2.1
    refine ⟨hpnd, hnd_midq, fun x hxp y hym => ?_⟩
    intro hxy; subst hxy
    have hym' : x ∈ q.tail.dropLast := (hmidq_mem x).mp hym
    have hx_ne_a : x ≠ a := by
      intro hxa; subst hxa
      rw [hq_split, List.nodup_cons, List.nodup_append] at hq_rev_nd
      exact hq_rev_nd.2.2.2 x hym x (List.mem_singleton_self x) rfl
    have hx_ne_b : x ≠ b := by
      intro hxb; subst hxb
      rw [hq_split, List.nodup_cons] at hq_rev_nd
      exact hq_rev_nd.1 (List.mem_append_left [a] hym)
    have hxp_mid : x ∈ p.tail.dropLast := list_mem_tail_dropLast_of_mem hph hpl hxp hx_ne_a hx_ne_b
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hxp_mid) (List.mem_toFinset.mpr hym')
  have hchain_l : l.IsChain G.Adj := by
    rw [List.isChain_append]
    rw [hq_split] at hq_rev_c
    cases hmq : midq with
    | nil =>
      refine ⟨hpc, by simp, by simp⟩
    | cons m mr =>
      rw [hmq] at hq_rev_c
      have hc1 : G.Adj b m := (List.isChain_cons_cons.mp hq_rev_c).1
      have hc2 : (m :: mr).IsChain G.Adj := by
        have hsub : ((m :: mr) ++ [a]).IsChain G.Adj := (List.isChain_cons_cons.mp hq_rev_c).2
        rw [List.isChain_append] at hsub
        exact hsub.1
      refine ⟨hpc, hc2, fun x hx y hy => ?_⟩
      rw [hpl] at hx; simp at hx; subst hx
      simp at hy; subst hy
      exact hc1
  have hhead_l : l.head? = some a := by
    cases p with
    | nil => simp at hph
    | cons x t => simpa [l] using hph
  have hlast_adj : ∃ z, l.getLast? = some z ∧ G.Adj z a := by
    rw [hq_split] at hq_rev_c
    cases hmq : midq with
    | nil =>
      refine ⟨b, ?_, ?_⟩
      · simpa [l, hmq] using hpl
      · rw [hmq] at hq_rev_c
        exact (List.isChain_cons_cons.mp hq_rev_c).1
    | cons m mr =>
      rw [hmq] at hq_rev_c
      have hne_mq : (m :: mr) ≠ [] := List.cons_ne_nil m mr
      refine ⟨(m :: mr).getLast hne_mq, ?_, ?_⟩
      · simp [l, hmq, List.getLast?_append_of_ne_nil _ hne_mq, List.getLast?_eq_some_getLast]
      · have hsub : ((m :: mr) ++ [a]).IsChain G.Adj := (List.isChain_cons_cons.mp hq_rev_c).2
        rw [List.isChain_append] at hsub
        exact hsub.2.2 _ (List.getLast?_eq_some_getLast hne_mq) a rfl
  obtain ⟨z, hlz, hadjz⟩ := hlast_adj
  obtain ⟨c, hcyc, hmemc⟩ := cycle_of_list l a z hlen_l hnd_l hchain_l hhead_l hlz hadjz
  refine ⟨c, hcyc, fun v => ?_⟩
  rw [hmemc]
  simp only [l, List.mem_append, hmidq_mem]
  constructor
  · rintro (hv | hv)
    · exact Or.inl hv
    · exact Or.inr (mem_of_mem_tail_dropLast hv)
  · rintro (hv | hv)
    · exact Or.inl hv
    · rcases mem_list_eq_head_or_last_or_mid hqh hql hv with rfl | rfl | hm
      · exact Or.inl (List.mem_of_head? hph)
      · exact Or.inl (List.mem_of_getLast? hpl)
      · exact Or.inr hm

lemma isSubdiv_of_hom_inj {m n₁ n₂ : ℕ} {H : SimpleGraph (Fin m)}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (f : Fin n₁ ↪ Fin n₂) (hf : ∀ u v, G₁.Adj u v → G₂.Adj (f u) (f v))
    (hsub : IsSubdiv H G₁) : IsSubdiv H G₂ := by
  rcases hsub with ⟨φ, P, hP, hmid, hdisj⟩
  refine ⟨φ.trans f, fun e => (P e).map f, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨hc, hnd, hh, hl⟩ := hP e
    refine ⟨?_, hnd.map f.injective, ?_, ?_⟩
    · exact List.isChain_map_of_isChain f (fun _ _ h => hf _ _ h) hc
    · simp [List.head?_map, hh]
    · simp [List.getLast?_map, hl]
  · intro e v hv
    have hmap : ((P e).map f).tail.dropLast = (P e).tail.dropLast.map f := by
      simp [List.map_tail, List.map_dropLast]
    rw [hmap, List.mem_map] at hv
    rcases hv with ⟨u, hu, rfl⟩
    rintro ⟨i, hi⟩
    exact hmid e u hu ⟨i, f.injective hi⟩
  · intro e₁ e₂ hne
    have hmap₁ : ((P e₁).map f).tail.dropLast = (P e₁).tail.dropLast.map f := by
      simp [List.map_tail, List.map_dropLast]
    have hmap₂ : ((P e₂).map f).tail.dropLast = (P e₂).tail.dropLast.map f := by
      simp [List.map_tail, List.map_dropLast]
    rw [hmap₁, hmap₂, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [List.mem_toFinset, List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨u₁, hu₁, rfl⟩
    rcases hx₂ with ⟨u₂, hu₂, hEq⟩
    have := f.injective hEq
    subst this
    exact Finset.disjoint_left.mp (hdisj e₁ e₂ hne)
      (List.mem_toFinset.mpr hu₁) (List.mem_toFinset.mpr hu₂)

lemma hasKuratowski_of_hom_inj {n₁ n₂ : ℕ}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (f : Fin n₁ ↪ Fin n₂) (hf : ∀ u v, G₁.Adj u v → G₂.Adj (f u) (f v))
    (hK : HasKuratowski G₁) : HasKuratowski G₂ := by
  rcases hK with h5 | h33
  · exact Or.inl (isSubdiv_of_hom_inj f hf h5)
  · exact Or.inr (isSubdiv_of_hom_inj f hf h33)

/-- Replace every adjacent pair `(x, y)` or `(y, x)` in `l` by inserting `v` between them. -/
def spliceVertex {α : Type*} [DecidableEq α] (x y v : α) : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: t =>
    if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then
      a :: v :: spliceVertex x y v (b :: t)
    else
      a :: spliceVertex x y v (b :: t)

lemma spliceVertex_head? {α : Type*} [DecidableEq α] (x y v : α) :
    ∀ l : List α, (spliceVertex x y v l).head? = l.head?
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by unfold spliceVertex; split_ifs <;> rfl

lemma spliceVertex_getLast? {α : Type*} [DecidableEq α] (x y v : α) :
    ∀ l : List α, (spliceVertex x y v l).getLast? = l.getLast?
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    unfold spliceVertex
    have hne : spliceVertex x y v (b :: t) ≠ [] := by
      intro h; have := spliceVertex_head? x y v (b :: t); rw [h] at this; simp at this
    split_ifs
    · rw [List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil hne,
        spliceVertex_getLast? x y v (b :: t)]
      rfl
    · rw [List.getLast?_cons_of_ne_nil hne, spliceVertex_getLast? x y v (b :: t)]
      rfl

lemma mem_spliceVertex {α : Type*} [DecidableEq α] (x y v : α) :
    ∀ {l : List α} {u : α}, u ∈ spliceVertex x y v l →
      u ∈ l ∨ (u = v ∧ ((x, y) ∈ l.zip l.tail ∨ (y, x) ∈ l.zip l.tail))
  | [], _, hu => by simp [spliceVertex] at hu
  | [a], _, hu => by simp [spliceVertex] at hu; exact Or.inl (by simp [hu])
  | a :: b :: t, u, hu => by
    unfold spliceVertex at hu
    split_ifs at hu with hxy
    · simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hrest
      · exact Or.inl List.mem_cons_self
      · refine Or.inr ⟨rfl, ?_⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
      · rcases mem_spliceVertex x y v hrest with hm | ⟨rfl, hpair⟩
        · exact Or.inl (List.mem_cons_of_mem _ hm)
        · refine Or.inr ⟨rfl, ?_⟩
          rcases hpair with h1 | h2
          · simp only [List.tail_cons] at h1; exact Or.inl (by simp [h1])
          · simp only [List.tail_cons] at h2; exact Or.inr (by simp [h2])
    · simp only [List.mem_cons] at hu
      rcases hu with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases mem_spliceVertex x y v hrest with hm | ⟨rfl, hpair⟩
        · exact Or.inl (List.mem_cons_of_mem _ hm)
        · refine Or.inr ⟨rfl, ?_⟩
          rcases hpair with h1 | h2
          · simp only [List.tail_cons] at h1; exact Or.inl (by simp [h1])
          · simp only [List.tail_cons] at h2; exact Or.inr (by simp [h2])

lemma mem_spliceVertex_of_mem {α : Type*} [DecidableEq α] (x y v : α) :
    ∀ {l : List α} {u : α}, u ∈ l → u ∈ spliceVertex x y v l
  | [], _, hu => by simp at hu
  | [a], _, hu => by simpa [spliceVertex] using hu
  | a :: b :: t, u, hu => by
    unfold spliceVertex
    rcases List.mem_cons.mp hu with rfl | hrest
    · split_ifs <;> simp
    · have ih := mem_spliceVertex_of_mem x y v hrest
      split_ifs <;> simp [ih]

lemma spliceVertex_nodup {α : Type*} [DecidableEq α] (x y v : α) (hxy : x ≠ y) :
    ∀ {l : List α}, l.Nodup → v ∉ l → (spliceVertex x y v l).Nodup
  | [], _, _ => by simp [spliceVertex]
  | [a], _, _ => by simp [spliceVertex]
  | a :: b :: t, hnd, hv => by
    have hnd1 := List.nodup_cons.mp hnd
    have hv1 : v ≠ a := fun h => hv (h ▸ List.mem_cons_self)
    have hv2 : v ∉ b :: t := fun h => hv (List.mem_cons_of_mem _ h)
    have ih := spliceVertex_nodup x y v hxy hnd1.2 hv2
    unfold spliceVertex
    split_ifs with hp
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ih⟩
      · simp only [List.mem_cons, not_or]
        refine ⟨hv1.symm, fun ha => ?_⟩
        rcases mem_spliceVertex x y v ha with hm | ⟨heq, _⟩
        · exact hnd1.1 hm
        · exact hv1 heq.symm
      · intro hvmem
        rcases mem_spliceVertex x y v hvmem with hm | ⟨_, hpair⟩
        · exact hv2 hm
        · -- a = x, b = y (or swapped), and (x, y) or (y, x) appears AGAIN in (b :: t), contradicting a ∉ b :: t!
          have ha_in : a ∈ b :: t := by
            rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hpair with h1 | h2
              · exact List.of_mem_zip h1 |>.1
              · exact List.mem_of_mem_tail (List.of_mem_zip h2).2
            · rcases hpair with h1 | h2
              · exact List.mem_of_mem_tail (List.of_mem_zip h1).2
              · exact List.of_mem_zip h2 |>.1
          exact hnd1.1 ha_in
    · rw [List.nodup_cons]
      refine ⟨fun ha => ?_, ih⟩
      rcases mem_spliceVertex x y v ha with hm | ⟨heq, _⟩
      · exact hnd1.1 hm
      · exact hv1 heq.symm

lemma spliceVertex_isChain {n : ℕ} {G : SimpleGraph (Fin n)} (x y v : Fin n)
    (hvx : G.Adj v x) (hvy : G.Adj v y) :
    ∀ {l : List (Fin n)},
      l.IsChain (fun a b => G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
      (spliceVertex x y v l).IsChain G.Adj
  | [], _ => by simp [spliceVertex]
  | [_], _ => by simp [spliceVertex]
  | a :: b :: t, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := spliceVertex_isChain x y v hvx hvy hc.2
    unfold spliceVertex
    have hhead : (spliceVertex x y v (b :: t)).head? = some b := spliceVertex_head? x y v (b :: t)
    cases hs : spliceVertex x y v (b :: t) with
    | nil => rw [hs] at hhead; simp at hhead
    | cons b' r =>
      rw [hs] at hhead ih
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      split_ifs with hp
      · rw [List.isChain_cons_cons, List.isChain_cons_cons]
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hvx.symm, hvy, ih⟩
        · exact ⟨hvy.symm, hvx, ih⟩
      · rw [List.isChain_cons_cons]
        rcases hc.1 with hadj | hpair
        · exact ⟨hadj, ih⟩
        · exact absurd hpair hp

lemma isSubdiv_of_suppress {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (v x y : Fin n) (hxv : x ≠ v) (hyv : y ≠ v) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (eSub : {w : Fin n // w ≠ v} ≃ Fin (n - 1))
    (G' : SimpleGraph (Fin (n - 1)))
    (hG' : ∀ a b : Fin (n - 1), G'.Adj a b →
      G.Adj (eSub.symm a).1 (eSub.symm b).1 ∨
      ((eSub.symm a).1 = x ∧ (eSub.symm b).1 = y) ∨
      ((eSub.symm a).1 = y ∧ (eSub.symm b).1 = x))
    (hsub : IsSubdiv H G') : IsSubdiv H G := by
  let f : Fin (n - 1) ↪ Fin n :=
    ⟨fun a => (eSub.symm a).1, fun a b h => eSub.symm.injective (Subtype.ext h)⟩
  have hf_ne : ∀ a, f a ≠ v := fun a => (eSub.symm a).2
  rcases hsub with ⟨φ, P, hP, hmid, hdisj⟩
  let Q : Edge H → List (Fin n) := fun e => spliceVertex x y v ((P e).map f)
  refine ⟨φ.trans f, Q, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨hc, hnd, hh, hl⟩ := hP e
    have hmap_nd : ((P e).map f).Nodup := hnd.map f.injective
    have hv_not : v ∉ (P e).map f := by
      rw [List.mem_map]; rintro ⟨a, _, ha⟩; exact hf_ne a ha
    have hmap_c : ((P e).map f).IsChain
        (fun a b => G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :=
      List.isChain_map_of_isChain f (fun _ _ h => hG' _ _ h) hc
    refine ⟨spliceVertex_isChain x y v hvx hvy hmap_c,
      spliceVertex_nodup x y v hxy hmap_nd hv_not, ?_, ?_⟩
    · rw [spliceVertex_head?, List.head?_map, hh]; rfl
    · rw [spliceVertex_getLast?, List.getLast?_map, hl]; rfl
  · intro e u hu
    have huQ : u ∈ Q e := mem_of_mem_tail_dropLast hu
    rcases mem_spliceVertex x y v huQ with hmap | ⟨rfl, _⟩
    · rw [List.mem_map] at hmap
      rcases hmap with ⟨a, ha, rfl⟩
      rintro ⟨i, hi⟩
      have hfi : a = φ i := f.injective hi.symm
      subst hfi
      have ha_ne_1 : φ i ≠ φ e.val.1 := by
        intro h1
        have hnd : (Q e).Nodup := spliceVertex_nodup x y v hxy ((hP e).2.1.map f.injective) (by
          rw [List.mem_map]; rintro ⟨b, _, hb⟩; exact hf_ne b hb)
        have hhQ : (Q e).head? = some (f (φ e.val.1)) := by
          rw [spliceVertex_head?, List.head?_map, (hP e).2.2.1]; rfl
        cases hqe : Q e with
        | nil => rw [hqe] at hhQ; simp at hhQ
        | cons z r =>
          rw [hqe] at hhQ hnd hu
          simp only [List.head?_cons, Option.some.injEq] at hhQ
          rw [List.nodup_cons] at hnd
          simp only [List.tail_cons] at hu
          exact hnd.1 (by rw [hhQ, ← h1]; exact List.mem_of_mem_dropLast hu)
      have ha_ne_2 : φ i ≠ φ e.val.2 := by
        intro h2
        have hnd : (Q e).Nodup := spliceVertex_nodup x y v hxy ((hP e).2.1.map f.injective) (by
          rw [List.mem_map]; rintro ⟨b, _, hb⟩; exact hf_ne b hb)
        have hlQ : (Q e).getLast? = some (f (φ e.val.2)) := by
          rw [spliceVertex_getLast?, List.getLast?_map, (hP e).2.2.2]; rfl
        have hneQ : Q e ≠ [] := by intro h; rw [h] at hlQ; simp at hlQ
        have hlast_eq : (Q e).getLast hneQ = f (φ e.val.2) := by
          rw [List.getLast?_eq_some_getLast hneQ] at hlQ; exact Option.some.inj hlQ
        have hsplit := List.dropLast_append_getLast hneQ
        rw [hlast_eq] at hsplit
        rw [← hsplit, List.nodup_append] at hnd
        have hu_dl : f (φ i) ∈ (Q e).dropLast := by
          cases hqe : Q e with
          | nil => exact absurd hqe hneQ
          | cons z r =>
            rw [hqe] at hu
            cases r with
            | nil => simp at hu
            | cons w r' =>
              simp only [List.tail_cons] at hu
              simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil w r'), hu]
        exact hnd.2.2 _ hu_dl _ (List.mem_singleton_self _) (by rw [h2])
      have ha_mid : φ i ∈ (P e).tail.dropLast :=
        list_mem_tail_dropLast_of_mem (hP e).2.2.1 (hP e).2.2.2 ha ha_ne_1 ha_ne_2
      exact hmid e (φ i) ha_mid ⟨i, rfl⟩
    · rintro ⟨i, hi⟩
      exact hf_ne (φ i) hi
  · intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [List.mem_toFinset] at hu₁ hu₂
    have hu₁Q : u ∈ Q e₁ := mem_of_mem_tail_dropLast hu₁
    have hu₂Q : u ∈ Q e₂ := mem_of_mem_tail_dropLast hu₂
    have hnot_branch : ∀ e (w : Fin n), w ∈ (Q e).tail.dropLast → w ≠ f (φ e.val.1) ∧ w ≠ f (φ e.val.2) := by
      intro e w hw
      have hnd : (Q e).Nodup := spliceVertex_nodup x y v hxy ((hP e).2.1.map f.injective) (by
        rw [List.mem_map]; rintro ⟨b, _, hb⟩; exact hf_ne b hb)
      have hhQ : (Q e).head? = some (f (φ e.val.1)) := by
        rw [spliceVertex_head?, List.head?_map, (hP e).2.2.1]; rfl
      have hlQ : (Q e).getLast? = some (f (φ e.val.2)) := by
        rw [spliceVertex_getLast?, List.getLast?_map, (hP e).2.2.2]; rfl
      constructor
      · intro h1; subst h1
        cases hqe : Q e with
        | nil => rw [hqe] at hhQ; simp at hhQ
        | cons z r =>
          rw [hqe] at hhQ hnd hw
          simp only [List.head?_cons, Option.some.injEq] at hhQ
          rw [List.nodup_cons] at hnd
          simp only [List.tail_cons] at hw
          exact hnd.1 (hhQ ▸ List.mem_of_mem_dropLast hw)
      · intro h2; subst h2
        have hneQ : Q e ≠ [] := by intro h; rw [h] at hlQ; simp at hlQ
        have hlast_eq : (Q e).getLast hneQ = f (φ e.val.2) := by
          rw [List.getLast?_eq_some_getLast hneQ] at hlQ; exact Option.some.inj hlQ
        have hsplit := List.dropLast_append_getLast hneQ
        rw [hlast_eq] at hsplit
        rw [← hsplit, List.nodup_append] at hnd
        have hw_dl : f (φ e.val.2) ∈ (Q e).dropLast := by
          cases hqe : Q e with
          | nil => exact absurd hqe hneQ
          | cons z r =>
            rw [hqe] at hw
            cases r with
            | nil => simp at hw
            | cons z' r' =>
              simp only [List.tail_cons] at hw
              simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil z' r'), hw]
        exact hnd.2.2 _ hw_dl _ (List.mem_singleton_self _) rfl
    rcases mem_spliceVertex x y v hu₁Q with hm₁ | ⟨huv₁, hp₁⟩
    · rcases mem_spliceVertex x y v hu₂Q with hm₂ | ⟨huv₂, _⟩
      · rw [List.mem_map] at hm₁ hm₂
        rcases hm₁ with ⟨a₁, ha₁, hfa₁⟩
        rcases hm₂ with ⟨a₂, ha₂, hfa₂⟩
        have hEq : a₂ = a₁ := f.injective (hfa₂.trans hfa₁.symm)
        subst a₂
        have hnb₁ := hnot_branch e₁ u hu₁
        have hnb₂ := hnot_branch e₂ u hu₂
        have ha₁_mid : a₁ ∈ (P e₁).tail.dropLast :=
          list_mem_tail_dropLast_of_mem (hP e₁).2.2.1 (hP e₁).2.2.2 ha₁
            (fun h => hnb₁.1 (hfa₁.symm.trans (congr_arg f h)))
            (fun h => hnb₁.2 (hfa₁.symm.trans (congr_arg f h)))
        have ha₂_mid : a₁ ∈ (P e₂).tail.dropLast :=
          list_mem_tail_dropLast_of_mem (hP e₂).2.2.1 (hP e₂).2.2.2 ha₂
            (fun h => hnb₂.1 (hfa₁.symm.trans (congr_arg f h)))
            (fun h => hnb₂.2 (hfa₁.symm.trans (congr_arg f h)))
        exact Finset.disjoint_left.mp (hdisj e₁ e₂ hne)
          (List.mem_toFinset.mpr ha₁_mid) (List.mem_toFinset.mpr ha₂_mid)
      · rw [List.mem_map] at hm₁
        rcases hm₁ with ⟨a, _, ha⟩
        exact hf_ne a (ha.trans huv₂)
    · rcases mem_spliceVertex x y v hu₂Q with hm₂ | ⟨_, hp₂⟩
      · rw [List.mem_map] at hm₂
        rcases hm₂ with ⟨a, _, ha⟩
        exact hf_ne a (ha.trans huv₁)
      · -- Both P e₁ and P e₂ contain adjacent pair {x, y}: so both x, y ∈ (P e₁).map f and (P e₂).map f!
        have get_xy : ∀ e, ((x, y) ∈ ((P e).map f).zip ((P e).map f).tail ∨
            (y, x) ∈ ((P e).map f).zip ((P e).map f).tail) →
            x ∈ (P e).map f ∧ y ∈ (P e).map f := by
          intro e hp
          rcases hp with h1 | h2
          · exact ⟨(List.of_mem_zip h1).1, List.mem_of_mem_tail (List.of_mem_zip h1).2⟩
          · exact ⟨List.mem_of_mem_tail (List.of_mem_zip h2).2, (List.of_mem_zip h2).1⟩
        obtain ⟨hx₁, hy₁⟩ := get_xy e₁ hp₁
        obtain ⟨hx₂, hy₂⟩ := get_xy e₂ hp₂
        rw [List.mem_map] at hx₁ hy₁ hx₂ hy₂
        rcases hx₁ with ⟨ax, hax₁, hfax⟩
        rcases hy₁ with ⟨ay, hay₁, hfay⟩
        rcases hx₂ with ⟨ax', hax₂, hfax'⟩
        rcases hy₂ with ⟨ay', hay₂, hfay'⟩
        have hax_eq : ax = ax' := f.injective (hfax.trans hfax'.symm)
        have hay_eq : ay = ay' := f.injective (hfay.trans hfay'.symm)
        subst hax_eq; subst hay_eq
        -- Neither ax nor ay can be in (P e₁).tail.dropLast AND (P e₂).tail.dropLast,
        -- nor in mid of one and endpoint of the other (since mid ∉ range φ)!
        -- Hence BOTH ax and ay are endpoints of BOTH e₁ and e₂!
        have both_end : ∀ w, w ∈ P e₁ → w ∈ P e₂ →
            (w = φ e₁.val.1 ∨ w = φ e₁.val.2) ∧ (w = φ e₂.val.1 ∨ w = φ e₂.val.2) := by
          intro w hw₁ hw₂
          rcases mem_list_eq_head_or_last_or_mid (hP e₁).2.2.1 (hP e₁).2.2.2 hw₁ with h1 | h1 | h1m
          · rcases mem_list_eq_head_or_last_or_mid (hP e₂).2.2.1 (hP e₂).2.2.2 hw₂ with h2 | h2 | h2m
            · exact ⟨Or.inl h1, Or.inl h2⟩
            · exact ⟨Or.inl h1, Or.inr h2⟩
            · exact absurd ⟨e₁.val.1, h1.symm⟩ (hmid e₂ w h2m)
          · rcases mem_list_eq_head_or_last_or_mid (hP e₂).2.2.1 (hP e₂).2.2.2 hw₂ with h2 | h2 | h2m
            · exact ⟨Or.inr h1, Or.inl h2⟩
            · exact ⟨Or.inr h1, Or.inr h2⟩
            · exact absurd ⟨e₁.val.2, h1.symm⟩ (hmid e₂ w h2m)
          · rcases mem_list_eq_head_or_last_or_mid (hP e₂).2.2.1 (hP e₂).2.2.2 hw₂ with h2 | h2 | h2m
            · exact absurd ⟨e₂.val.1, h2.symm⟩ (hmid e₁ w h1m)
            · exact absurd ⟨e₂.val.2, h2.symm⟩ (hmid e₁ w h1m)
            · exact absurd (List.mem_toFinset.mpr h2m)
                (Finset.disjoint_left.mp (hdisj e₁ e₂ hne) (List.mem_toFinset.mpr h1m))
        obtain ⟨hx1e, hx2e⟩ := both_end ax hax₁ hax₂
        obtain ⟨hy1e, hy2e⟩ := both_end ay hay₁ hay₂
        have haxy : ax ≠ ay := fun h => hxy (hfax.symm.trans (congr_arg f h |>.trans hfay))
        have heq_e : e₁ = e₂ := by
          apply Subtype.ext
          rcases hx1e with h1a | h1a <;> rcases hy1e with h1b | h1b
          · exact absurd (h1a.trans h1b.symm) haxy
          · rcases hx2e with h2a | h2a <;> rcases hy2e with h2b | h2b
            · exact absurd (h2a.trans h2b.symm) haxy
            · exact Prod.ext (φ.injective (h1a.symm.trans h2a)) (φ.injective (h1b.symm.trans h2b))
            · exfalso
              have ha := φ.injective (h1a.symm.trans h2a)
              have hb := φ.injective (h1b.symm.trans h2b)
              have hlt := e₁.2.1; rw [ha, hb] at hlt; exact not_lt_of_gt e₂.2.1 hlt
            · exact absurd (h2a.trans h2b.symm) haxy
          · rcases hx2e with h2a | h2a <;> rcases hy2e with h2b | h2b
            · exact absurd (h2a.trans h2b.symm) haxy
            · exfalso
              have ha := φ.injective (h1a.symm.trans h2a)
              have hb := φ.injective (h1b.symm.trans h2b)
              have hlt := e₁.2.1; rw [ha, hb] at hlt; exact not_lt_of_gt e₂.2.1 hlt
            · exact Prod.ext (φ.injective (h1b.symm.trans h2b)) (φ.injective (h1a.symm.trans h2a))
            · exact absurd (h2a.trans h2b.symm) haxy
          · exact absurd (h1a.trans h1b.symm) haxy
        exact hne heq_e

/-! ### Part 4B: Degree Reduction, Forest Leaf Lemma, 3-Connectivity, and `n = 5` -/

lemma card_ge_five {n : ℕ} {G : SimpleGraph (Fin n)}
    (hAvoid : ∀ S : Finset (Fin n), S.card ≤ 2 → HasCycleAvoid G S) : 5 ≤ n := by
  by_contra hlt
  push Not at hlt
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨u, _, _, _⟩ := hAvoid ∅ (by simp)
    exact Fin.elim0 u
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    let u : Fin n := ⟨0, hpos⟩
    let v : Fin n := ⟨min 1 (n - 1), by omega⟩
    have hcard_uv : ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    obtain ⟨w, c, hc, hnav⟩ := hAvoid {u, v} hcard_uv
    obtain ⟨hlen, hnd, _, _, _, hmem⟩ := list_of_cycle hc
    have hsub : c.support.dropLast.toFinset ⊆ Finset.univ \ ({u, v} : Finset (Fin n)) := by
      intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnav x ((hmem x).mp hx)⟩
    have hcard_l : 3 ≤ c.support.dropLast.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd]; exact hlen
    have hcard_rhs : (Finset.univ \ ({u, v} : Finset (Fin n))).card ≤ 2 := by
      have hsub2 : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub2, Finset.card_fin]
      by_cases hn1 : n = 1
      · omega
      · have huv : u ≠ v := by
          intro h; have := congr_arg Fin.val h; simp [u, v] at this; omega
        rw [Finset.card_pair huv]; omega
    exact absurd (hcard_l.trans (Finset.card_le_card hsub)) (by omega)

lemma list_isChain_getElem {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.IsChain R → ∀ (i : ℕ) (hi : i + 1 < l.length),
      R l[i] l[i + 1]
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | a :: b :: t, hc, 0, _ => (List.isChain_cons_cons.mp hc).1
  | a :: b :: t, hc, i + 1, hi => by
    have hi' : i + 1 < (b :: t).length := by simp at hi ⊢; omega
    exact list_isChain_getElem (List.isChain_cons_cons.mp hc).2 i hi'

lemma isChain_map_on {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} (g : α → β) :
    ∀ {l : List α}, l.IsChain R → (∀ a ∈ l, ∀ b ∈ l, R a b → S (g a) (g b)) →
      (l.map g).IsChain S
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: t, hc, hmap => by
    rw [List.isChain_cons_cons] at hc
    simp only [List.map_cons, List.isChain_cons_cons]
    refine ⟨hmap a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self) hc.1, ?_⟩
    exact isChain_map_on g hc.2
      (fun x hx y hy h => hmap x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h)

lemma cycle_vertex_two_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : c.IsCycle) {v : Fin n} (hv : v ∈ c.support) :
    ∃ x y : Fin n, x ≠ y ∧ x ∈ c.support ∧ y ∈ c.support ∧ G.Adj v x ∧ G.Adj v y := by
  obtain ⟨hlen, hnd, hch, hhead, ⟨b, hlast, hbu⟩, hmem⟩ := list_of_cycle hc
  set l := c.support.dropLast
  have hvl : v ∈ l := (hmem v).mpr hv
  obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hvl
  have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hl0 : l[0]'(by omega) = u := by
    have : l.head? = some (l[0]'(by omega)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rw [hhead] at this; exact Option.some.inj this.symm
  have hll : l[l.length - 1]'(by omega) = b := by
    have : l.getLast? = some (l[l.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    rw [hlast] at this; exact Option.some.inj this.symm
  let ip := (i + 1) % l.length
  let im := (i + l.length - 1) % l.length
  have hip_lt : ip < l.length := Nat.mod_lt _ (by omega)
  have him_lt : im < l.length := Nat.mod_lt _ (by omega)
  have hip_ne : ip ≠ im := by
    intro heq
    have h1 : (i + 1) % l.length = (i + l.length - 1) % l.length := heq
    by_cases hi0 : i = 0
    · subst hi0; simp [Nat.mod_eq_of_lt (by omega : 1 < l.length),
        Nat.mod_eq_of_lt (by omega : l.length - 1 < l.length)] at h1; omega
    · by_cases hil : i + 1 = l.length
      · have hL : (i + 1) % l.length = 0 := by rw [hil, Nat.mod_self]
        have hR : (i + l.length - 1) % l.length = l.length - 2 := by
          have : i + l.length - 1 = (l.length - 2) + l.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hL, hR] at h1; omega
      · have hL : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        have hR : (i + l.length - 1) % l.length = i - 1 := by
          have : i + l.length - 1 = (i - 1) + l.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hL, hR] at h1; omega
  have hadj_p : G.Adj l[i] l[ip] := by
    by_cases hil : i + 1 = l.length
    · have hip0 : ip = 0 := by dsimp [ip]; rw [hil, Nat.mod_self]
      have hil1 : i = l.length - 1 := by omega
      simp only [hip0, hil1, hl0, hll]; exact hbu
    · have hip1 : ip = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hip1]; exact list_isChain_getElem hch i (by omega)
  have hadj_m : G.Adj l[i] l[im] := by
    by_cases hi0 : i = 0
    · have him1 : im = l.length - 1 := by
        simp [im, hi0, Nat.mod_eq_of_lt (by omega : l.length - 1 < l.length)]
      simp only [hi0, him1, hl0, hll]; exact hbu.symm
    · have him1 : im = i - 1 := by
        dsimp [im]
        have : i + l.length - 1 = (i - 1) + l.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hstep : G.Adj l[i - 1] l[i] := by
        have h1 := list_isChain_getElem hch (i - 1) (by omega)
        have h2 : l[(i - 1) + 1]'(by omega) = l[i] := by congr 1; omega
        rwa [h2] at h1
      simp only [him1]; exact hstep.symm
  refine ⟨l[ip], l[im], ?_, (hmem _).mp (List.getElem_mem hip_lt),
    (hmem _).mp (List.getElem_mem him_lt), hvi ▸ hadj_p, hvi ▸ hadj_m⟩
  intro heq
  have hinj := (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨ip, hip_lt⟩) (a₂ := ⟨im, him_lt⟩) heq
  exact hip_ne (congr_arg Fin.val hinj)

lemma cycle_rotate_head {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {c : G.Walk u u} (hc : c.IsCycle) (hv : v ∈ c.support) :
    ∃ l : List (Fin n), 3 ≤ l.length ∧ l.Nodup ∧ l.IsChain G.Adj ∧
      l.head? = some v ∧ (∃ b, l.getLast? = some b ∧ G.Adj b v) ∧
      (∀ w, w ∈ l ↔ w ∈ c.support) := by
  obtain ⟨hlen, hnd, hch, hhead, ⟨b, hlast, hbu⟩, hmem⟩ := list_of_cycle hc
  set l := c.support.dropLast
  have hvl : v ∈ l := (hmem v).mpr hv
  obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hvl
  let l' := l.drop i ++ l.take i
  have hlen' : l'.length = l.length := by simp [l']; omega
  have hmem' : ∀ w, w ∈ l' ↔ w ∈ l := by
    intro w
    have hsplit : l.take i ++ l.drop i = l := List.take_append_drop i l
    simp only [l', List.mem_append]
    conv_rhs => rw [← hsplit, List.mem_append]
    tauto
  have hnd' : l'.Nodup := by
    have hsplit : l.take i ++ l.drop i = l := List.take_append_drop i l
    rw [← hsplit, List.nodup_append] at hnd
    rw [List.nodup_append]
    exact ⟨hnd.2.1, hnd.1, fun x hx y hy => fun h => hnd.2.2 y hy x hx h.symm⟩
  have hdrop_ne : l.drop i ≠ [] := by intro h; have := congr_arg List.length h; simp at this; omega
  have hhead' : l'.head? = some v := by
    dsimp only [l']
    rw [List.head?_append_of_ne_nil _ hdrop_ne, List.head?_drop,
      List.getElem?_eq_getElem hi, hvi]
  have hch_drop : (l.drop i).IsChain G.Adj := by
    have hsplit : l.take i ++ l.drop i = l := List.take_append_drop i l
    rw [← hsplit, List.isChain_append] at hch; exact hch.2.1
  have hch_take : (l.take i).IsChain G.Adj := by
    have hsplit : l.take i ++ l.drop i = l := List.take_append_drop i l
    rw [← hsplit, List.isChain_append] at hch; exact hch.1
  have hch' : l'.IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hch_drop, hch_take, fun x hx y hy => ?_⟩
    have hx_last : l.getLast? = some x := by
      have hsplit : l.take i ++ l.drop i = l := List.take_append_drop i l
      rw [← hsplit, List.getLast?_append_of_ne_nil _ hdrop_ne]; exact hx
    have hx_eq : x = b := Option.some.inj (hx_last.symm.trans hlast)
    have hy_head : l.head? = some y := by
      have hsplit : l.take i ++ l.drop i = l := List.take_append_drop i l
      have htk_ne : l.take i ≠ [] := by intro h; rw [h] at hy; simp at hy
      rw [← hsplit, List.head?_append_of_ne_nil _ htk_ne]; exact hy
    have hy_eq : y = u := Option.some.inj (hy_head.symm.trans hhead)
    rw [hx_eq, hy_eq]; exact hbu
  have hlast_adj : ∃ z, l'.getLast? = some z ∧ G.Adj z v := by
    by_cases hi0 : i = 0
    · subst hi0
      have hl'_eq : l' = l := by simp [l']
      have hvu : v = u := by
        rw [← hvi]
        have : l.head? = some (l[0]'hi) := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi]
        rw [hhead] at this; exact Option.some.inj this.symm
      rw [hl'_eq, hvu]; exact ⟨b, hlast, hbu⟩
    · have htk_ne : l.take i ≠ [] := by
        intro h; have := congr_arg List.length h
        rw [List.length_take_of_le (Nat.le_of_lt hi), List.length_nil] at this; omega
      have htk_last : (l.take i).getLast? = some (l[i - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast htk_ne, List.getLast_eq_getElem, List.getElem_take]
        congr 1; simp [List.length_take_of_le (Nat.le_of_lt hi)]
      refine ⟨l[i - 1]'(by omega), ?_, ?_⟩
      · rw [List.getLast?_append_of_ne_nil _ htk_ne]; exact htk_last
      · have hstep := list_isChain_getElem hch (i - 1) (by omega)
        have h2 : l[(i - 1) + 1]'(by omega) = l[i] := by congr 1; omega
        rw [h2, hvi] at hstep; exact hstep
  exact ⟨l', by omega, hnd', hch', hhead', hlast_adj, fun w => (hmem' w).trans (hmem w)⟩

lemma deg_le_one_step {n : ℕ} {G : SimpleGraph (Fin n)}
    (hNo2 : NoTwoDisjointCycles G)
    (hAvoid : ∀ S : Finset (Fin n), S.card ≤ 2 → HasCycleAvoid G S)
    (v : Fin n) (hdeg : (G.neighborFinset v).card ≤ 1)
    (ih : ∀ G' : SimpleGraph (Fin (n - 1)), NoTwoDisjointCycles G' →
      (∀ S : Finset (Fin (n - 1)), S.card ≤ 2 → HasCycleAvoid G' S) → HasKuratowski G') :
    HasKuratowski G := by
  have hn5 : 5 ≤ n := card_ge_five hAvoid
  have hcard : Fintype.card {w : Fin n // w ≠ v} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp [Fintype.card_unique]
  let eSub : {w : Fin n // w ≠ v} ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcard
  let f : Fin (n - 1) ↪ Fin n :=
    ⟨fun a => (eSub.symm a).1, fun a b h => eSub.symm.injective (Subtype.ext h)⟩
  let G' : SimpleGraph (Fin (n - 1)) := G.comap f
  have hv_no_cyc : ∀ (u : Fin n) (c : G.Walk u u), c.IsCycle → v ∉ c.support := by
    intro u c hc hvc
    obtain ⟨x, y, hxy, _, _, hvx, hvy⟩ := cycle_vertex_two_neighbors hc hvc
    have hsub : ({x, y} : Finset (Fin n)) ⊆ G.neighborFinset v := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]; rcases hw with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hxy] at this; omega
  have hNo2' : NoTwoDisjointCycles G' := by
    intro u₁ u₂ c₁ c₂ hc₁ hc₂
    let hom : G' →g G := ⟨f, fun h => h⟩
    have hc₁' : (c₁.map hom).IsCycle := hc₁.map f.injective
    have hc₂' : (c₂.map hom).IsCycle := hc₂.map f.injective
    obtain ⟨w, hw₁, hw₂⟩ := hNo2 _ _ _ _ hc₁' hc₂'
    rw [Walk.support_map, List.mem_map] at hw₁ hw₂
    rcases hw₁ with ⟨a₁, ha₁, rfl⟩
    rcases hw₂ with ⟨a₂, ha₂, hEq⟩
    exact ⟨a₁, ha₁, f.injective hEq ▸ ha₂⟩
  have hAvoid' : ∀ S : Finset (Fin (n - 1)), S.card ≤ 2 → HasCycleAvoid G' S := by
    intro S hS
    obtain ⟨u, c, hc, hnav⟩ := hAvoid (S.image f) (Finset.card_image_le.trans hS)
    obtain ⟨hlen, hnd, hch, hhead, ⟨b, hlast, hbu⟩, hmem⟩ := list_of_cycle hc
    have hne_v : ∀ w ∈ c.support.dropLast, w ≠ v := by
      intro w hw hEq; subst hEq; exact hv_no_cyc u c hc ((hmem _).mp hw)
    let liftW : Fin n → Fin (n - 1) := fun w =>
      if h : w ≠ v then eSub ⟨w, h⟩ else ⟨0, by omega⟩
    have hlift_f : ∀ w, w ≠ v → f (liftW w) = w := by
      intro w hw; dsimp only [f, liftW]; rw [dif_pos hw]; exact congr_arg Subtype.val (eSub.symm_apply_apply ⟨w, hw⟩)
    let l' := c.support.dropLast.map liftW
    have hl'_nd : l'.Nodup := by
      refine List.Nodup.map_on ?_ hnd
      intro x hx y hy hEq
      have h1 := hlift_f x (hne_v x hx)
      have h2 := hlift_f y (hne_v y hy)
      rw [← h1, ← h2, hEq]
    have hl'_ch : l'.IsChain G'.Adj :=
      isChain_map_on liftW hch fun x hx y hy hxy => by
        show G.Adj (f (liftW x)) (f (liftW y))
        rw [hlift_f x (hne_v x hx), hlift_f y (hne_v y hy)]; exact hxy
    have hbu' : G'.Adj (liftW b) (liftW u) := by
      show G.Adj (f (liftW b)) (f (liftW u))
      rw [hlift_f b (hne_v b (List.mem_of_getLast? hlast)),
          hlift_f u (hne_v u (List.mem_of_head? hhead))]
      exact hbu
    obtain ⟨c', hc', hmem'⟩ := cycle_of_list l' (liftW u) (liftW b)
      (by rw [List.length_map]; exact hlen) hl'_nd hl'_ch
      (by rw [List.head?_map, hhead]; rfl) (by rw [List.getLast?_map, hlast]; rfl) hbu'
    refine ⟨liftW u, c', hc', fun a ha haS => ?_⟩
    rw [hmem', List.mem_map] at ha
    rcases ha with ⟨w, hw, rfl⟩
    have hfa : f (liftW w) = w := hlift_f w (hne_v w hw)
    exact hnav w ((hmem w).mp hw) (Finset.mem_image.mpr ⟨liftW w, haS, hfa⟩)
  exact hasKuratowski_of_hom_inj f (fun _ _ h => h) (ih G' hNo2' hAvoid')

lemma deg_two_step {n : ℕ} {G : SimpleGraph (Fin n)}
    (hNo2 : NoTwoDisjointCycles G)
    (hAvoid : ∀ S : Finset (Fin n), S.card ≤ 2 → HasCycleAvoid G S)
    (v : Fin n) (hdeg : (G.neighborFinset v).card = 2)
    (ih : ∀ G' : SimpleGraph (Fin (n - 1)), NoTwoDisjointCycles G' →
      (∀ S : Finset (Fin (n - 1)), S.card ≤ 2 → HasCycleAvoid G' S) → HasKuratowski G') :
    HasKuratowski G := by
  have hn5 : 5 ≤ n := card_ge_five hAvoid
  obtain ⟨x, y, hxy, hNxy⟩ := Finset.card_eq_two.mp hdeg
  have hvx : G.Adj v x := by
    have : x ∈ G.neighborFinset v := by rw [hNxy]; simp
    exact (mem_neighborFinset G v x).mp this
  have hvy : G.Adj v y := by
    have : y ∈ G.neighborFinset v := by rw [hNxy]; simp
    exact (mem_neighborFinset G v y).mp this
  have hv_only : ∀ w, G.Adj v w → w = x ∨ w = y := by
    intro w hw
    have : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hw
    rw [hNxy] at this; simpa using this
  have hxv : x ≠ v := (G.ne_of_adj hvx).symm
  have hyv : y ≠ v := (G.ne_of_adj hvy).symm
  by_cases hadj_xy : G.Adj x y
  · exfalso
    have htri_ch : ([v, x, y] : List (Fin n)).IsChain G.Adj := by
      simp [List.isChain_cons_cons, hvx, hadj_xy]
    have htri_nd : ([v, x, y] : List (Fin n)).Nodup := by
      simp [hxv.symm, hyv.symm, hxy]
    obtain ⟨c₁, hc₁, hmem₁⟩ := cycle_of_list [v, x, y] v y (by simp) htri_nd htri_ch rfl rfl hvy.symm
    obtain ⟨u₂, c₂, hc₂, hnav₂⟩ := hAvoid {x, y} Finset.card_le_two
    obtain ⟨w, hw₁, hw₂⟩ := hNo2 v u₂ c₁ c₂ hc₁ hc₂
    rw [hmem₁] at hw₁
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁
    rcases hw₁ with hwv | hwx | hwy
    · subst w
      obtain ⟨a, _, _, ha₂, _, hva, _⟩ := cycle_vertex_two_neighbors hc₂ hw₂
      rcases hv_only a hva with rfl | rfl
      · exact hnav₂ a ha₂ (by simp)
      · exact hnav₂ a ha₂ (by simp)
    · subst w; exact hnav₂ x hw₂ (by simp)
    · subst w; exact hnav₂ y hw₂ (by simp)
  · have hcard : Fintype.card {w : Fin n // w ≠ v} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp [Fintype.card_unique]
    let eSub : {w : Fin n // w ≠ v} ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcard
    let f : Fin (n - 1) ↪ Fin n :=
      ⟨fun a => (eSub.symm a).1, fun a b h => eSub.symm.injective (Subtype.ext h)⟩
    have hf_ne : ∀ a, f a ≠ v := fun a => (eSub.symm a).2
    let G' : SimpleGraph (Fin (n - 1)) :=
      { Adj := fun a b => G.Adj (f a) (f b) ∨ (f a = x ∧ f b = y) ∨ (f a = y ∧ f b = x)
        symm := ⟨fun a b h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
          · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun a h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact G.loopless.irrefl (f a) h
          · exact hxy (h1.symm.trans h2)
          · exact hxy (h2.symm.trans h1)⟩ }
    have lift_cyc : ∀ (u : Fin (n - 1)) (c : G'.Walk u u), c.IsCycle →
        ∃ (u₀ : Fin n) (c₀ : G.Walk u₀ u₀), c₀.IsCycle ∧
          ∀ w ∈ c₀.support, (∃ a ∈ c.support, f a = w) ∨
            (w = v ∧ (∃ a ∈ c.support, f a = x) ∧ (∃ b ∈ c.support, f b = y)) := by
      intro u c hc
      obtain ⟨hlen, hnd, hch, hhead, ⟨b, hlast, hbu⟩, hmem⟩ := list_of_cycle hc
      set l := c.support.dropLast
      let lm := l.map f
      have hlm_nd : lm.Nodup := hnd.map f.injective
      have hv_not : v ∉ lm := by rw [List.mem_map]; rintro ⟨a, _, ha⟩; exact hf_ne a ha
      have hlm_ch : lm.IsChain (fun p q => G.Adj p q ∨ (p = x ∧ q = y) ∨ (p = y ∧ q = x)) :=
        List.isChain_map_of_isChain f (fun _ _ h => h) hch
      let ls := spliceVertex x y v lm
      have hls_ch : ls.IsChain G.Adj := spliceVertex_isChain x y v hvx hvy hlm_ch
      have hls_nd : ls.Nodup := spliceVertex_nodup x y v hxy hlm_nd hv_not
      have hls_h : ls.head? = some (f u) := by rw [spliceVertex_head?, List.head?_map, hhead]; rfl
      have hls_l : ls.getLast? = some (f b) := by rw [spliceVertex_getLast?, List.getLast?_map, hlast]; rfl
      have hls_len : 3 ≤ ls.length := by
        have hsub : lm.toFinset ⊆ ls.toFinset := by
          intro w hw; rw [List.mem_toFinset] at hw ⊢; exact mem_spliceVertex_of_mem x y v hw
        have := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hlm_nd, List.toFinset_card_of_nodup hls_nd, List.length_map] at this
        omega
      have hls_mem : ∀ w ∈ ls, (∃ a ∈ c.support, f a = w) ∨
          (w = v ∧ (∃ a ∈ c.support, f a = x) ∧ (∃ b ∈ c.support, f b = y)) := by
        intro w hw
        rcases mem_spliceVertex x y v hw with hm | ⟨rfl, hp⟩
        · rw [List.mem_map] at hm; rcases hm with ⟨a, ha, rfl⟩
          exact Or.inl ⟨a, (hmem a).mp ha, rfl⟩
        · refine Or.inr ⟨rfl, ?_, ?_⟩
          · have hx_in : x ∈ lm := by
              rcases hp with h1 | h2
              · exact (List.of_mem_zip h1).1
              · exact List.mem_of_mem_tail (List.of_mem_zip h2).2
            rw [List.mem_map] at hx_in; rcases hx_in with ⟨a, ha, hfa⟩
            exact ⟨a, (hmem a).mp ha, hfa⟩
          · have hy_in : y ∈ lm := by
              rcases hp with h1 | h2
              · exact List.mem_of_mem_tail (List.of_mem_zip h1).2
              · exact (List.of_mem_zip h2).1
            rw [List.mem_map] at hy_in; rcases hy_in with ⟨a, ha, hfa⟩
            exact ⟨a, (hmem a).mp ha, hfa⟩
      rcases hbu with hbuG | ⟨hbx, huy⟩ | ⟨hby, hux⟩
      · obtain ⟨c₀, hc₀, hmem₀⟩ := cycle_of_list ls (f u) (f b) hls_len hls_nd hls_ch hls_h hls_l hbuG
        exact ⟨f u, c₀, hc₀, fun w hw => hls_mem w ((hmem₀ w).mp hw)⟩
      · have hv_not_ls : v ∉ ls := by
          intro hvs
          rcases mem_spliceVertex x y v hvs with hm | ⟨_, hp⟩
          · exact hv_not hm
          · have hlm_len : 3 ≤ lm.length := by simp [lm, hlen]
            have hlm_h : lm.head? = some y := by rw [List.head?_map, hhead]; simp [huy]
            have hlm_l : lm.getLast? = some x := by rw [List.getLast?_map, hlast]; simp [hbx]
            cases hlm_eq : lm with
            | nil => rw [hlm_eq] at hlm_h; simp at hlm_h
            | cons p t =>
              rw [hlm_eq] at hlm_h hlm_l hlm_nd hlm_len hp
              simp only [List.head?_cons, Option.some.injEq] at hlm_h; subst p
              cases t with
              | nil => simp at hlm_len
              | cons q r =>
                cases r with
                | nil => simp at hlm_len
                | cons s r' =>
                  rw [List.nodup_cons] at hlm_nd
                  have hzip1 : ∀ pr, pr ∈ (y :: q :: s :: r').zip (y :: q :: s :: r').tail ↔
                      pr = (y, q) ∨ pr ∈ (q :: s :: r').zip (q :: s :: r').tail := by
                    intro pr; simp [List.tail_cons, List.zip_cons_cons]
                  rw [hzip1, hzip1] at hp
                  rcases hp with (h1 | h1) | (h2 | h2)
                  · exact hxy (Prod.mk.inj h1).1
                  · exact hlm_nd.1 (List.mem_of_mem_tail (List.of_mem_zip h1).2)
                  · have hqx : q = x := (Prod.mk.inj h2).2.symm; subst hqx
                    have hx_in : q ∈ s :: r' := by
                      have : (y :: q :: s :: r').getLast? = some ((s :: r').getLast (List.cons_ne_nil s r')) := by
                        simp [List.getLast?_eq_some_getLast]
                      rw [hlm_l] at this
                      rw [Option.some.inj this]
                      exact List.getLast_mem (List.cons_ne_nil s r')
                    exact (List.nodup_cons.mp hlm_nd.2).1 hx_in
                  · exact hlm_nd.1 (List.of_mem_zip h2).1
        let ls' := ls ++ [v]
        have hls'_nd : ls'.Nodup := by
          rw [List.nodup_append]
          refine ⟨hls_nd, List.nodup_singleton v, fun a ha b' hb' hEq => ?_⟩
          simp only [List.mem_singleton] at hb'; subst hb'; subst hEq; exact hv_not_ls ha
        have hls'_ch : ls'.IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hls_ch, by simp, fun p hp q hq => ?_⟩
          rw [hls_l] at hp; simp at hp; subst hp
          simp at hq; subst hq
          rw [hbx]; exact hvx.symm
        have hls'_h : ls'.head? = some (f u) := by
          cases hls_eq : ls with
          | nil => rw [hls_eq] at hls_h; simp at hls_h
          | cons _ _ => rw [hls_eq] at hls_h; simpa [ls', hls_eq] using hls_h
        have hls'_l : ls'.getLast? = some v := by simp [ls']
        obtain ⟨c₀, hc₀, hmem₀⟩ := cycle_of_list ls' (f u) v (by simp [ls']; omega) hls'_nd hls'_ch
          hls'_h hls'_l (by rw [huy]; exact hvy)
        refine ⟨f u, c₀, hc₀, fun w hw => ?_⟩
        rw [hmem₀, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw1 | rfl
        · exact hls_mem w hw1
        · exact Or.inr ⟨rfl, ⟨b, (hmem b).mp (List.mem_of_getLast? hlast), hbx⟩,
            ⟨u, (hmem u).mp (List.mem_of_head? hhead), huy⟩⟩
      · have hv_not_ls : v ∉ ls := by
          intro hvs
          rcases mem_spliceVertex x y v hvs with hm | ⟨_, hp⟩
          · exact hv_not hm
          · have hlm_len : 3 ≤ lm.length := by simp [lm, hlen]
            have hlm_h : lm.head? = some x := by rw [List.head?_map, hhead]; simp [hux]
            have hlm_l : lm.getLast? = some y := by rw [List.getLast?_map, hlast]; simp [hby]
            cases hlm_eq : lm with
            | nil => rw [hlm_eq] at hlm_h; simp at hlm_h
            | cons p t =>
              rw [hlm_eq] at hlm_h hlm_l hlm_nd hlm_len hp
              simp only [List.head?_cons, Option.some.injEq] at hlm_h; subst p
              cases t with
              | nil => simp at hlm_len
              | cons q r =>
                cases r with
                | nil => simp at hlm_len
                | cons s r' =>
                  rw [List.nodup_cons] at hlm_nd
                  have hzip1 : ∀ pr, pr ∈ (x :: q :: s :: r').zip (x :: q :: s :: r').tail ↔
                      pr = (x, q) ∨ pr ∈ (q :: s :: r').zip (q :: s :: r').tail := by
                    intro pr; simp [List.tail_cons, List.zip_cons_cons]
                  rw [hzip1, hzip1] at hp
                  rcases hp with (h1 | h1) | (h2 | h2)
                  · have hqy : q = y := (Prod.mk.inj h1).2.symm; subst hqy
                    have hy_in : q ∈ s :: r' := by
                      have : (x :: q :: s :: r').getLast? = some ((s :: r').getLast (List.cons_ne_nil s r')) := by
                        simp [List.getLast?_eq_some_getLast]
                      rw [hlm_l] at this
                      rw [Option.some.inj this]
                      exact List.getLast_mem (List.cons_ne_nil s r')
                    exact (List.nodup_cons.mp hlm_nd.2).1 hy_in
                  · exact hlm_nd.1 (List.of_mem_zip h1).1
                  · exact hxy (Prod.mk.inj h2).1.symm
                  · exact hlm_nd.1 (List.mem_of_mem_tail (List.of_mem_zip h2).2)
        let ls' := ls ++ [v]
        have hls'_nd : ls'.Nodup := by
          rw [List.nodup_append]
          refine ⟨hls_nd, List.nodup_singleton v, fun a ha b' hb' hEq => ?_⟩
          simp only [List.mem_singleton] at hb'; subst hb'; subst hEq; exact hv_not_ls ha
        have hls'_ch : ls'.IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hls_ch, by simp, fun p hp q hq => ?_⟩
          rw [hls_l] at hp; simp at hp; subst hp
          simp at hq; subst hq
          rw [hby]; exact hvy.symm
        have hls'_h : ls'.head? = some (f u) := by
          cases hls_eq : ls with
          | nil => rw [hls_eq] at hls_h; simp at hls_h
          | cons _ _ => rw [hls_eq] at hls_h; simpa [ls', hls_eq] using hls_h
        have hls'_l : ls'.getLast? = some v := by simp [ls']
        obtain ⟨c₀, hc₀, hmem₀⟩ := cycle_of_list ls' (f u) v (by simp [ls']; omega) hls'_nd hls'_ch
          hls'_h hls'_l (by rw [hux]; exact hvx)
        refine ⟨f u, c₀, hc₀, fun w hw => ?_⟩
        rw [hmem₀, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw1 | rfl
        · exact hls_mem w hw1
        · exact Or.inr ⟨rfl, ⟨u, (hmem u).mp (List.mem_of_head? hhead), hux⟩,
            ⟨b, (hmem b).mp (List.mem_of_getLast? hlast), hby⟩⟩
    have hNo2' : NoTwoDisjointCycles G' := by
      intro u₁ u₂ c₁ c₂ hc₁ hc₂
      obtain ⟨u₁', c₁', hc₁', hsub₁⟩ := lift_cyc u₁ c₁ hc₁
      obtain ⟨u₂', c₂', hc₂', hsub₂⟩ := lift_cyc u₂ c₂ hc₂
      obtain ⟨w, hw₁, hw₂⟩ := hNo2 u₁' u₂' c₁' c₂' hc₁' hc₂'
      rcases hsub₁ w hw₁ with ⟨a₁, ha₁, hfa₁⟩ | ⟨rfl, ⟨a₁, ha₁, hfa₁⟩, _⟩
      · rcases hsub₂ w hw₂ with ⟨a₂, ha₂, hfa₂⟩ | ⟨rfl, _, _⟩
        · exact ⟨a₁, ha₁, f.injective (hfa₂.trans hfa₁.symm) ▸ ha₂⟩
        · exact absurd hfa₁ (hf_ne a₁)
      · rcases hsub₂ w hw₂ with ⟨a₂, _, hfa₂⟩ | ⟨_, ⟨a₂, ha₂, hfa₂⟩, _⟩
        · exact absurd hfa₂ (hf_ne a₂)
        · exact ⟨a₁, ha₁, f.injective (hfa₂.trans hfa₁.symm) ▸ ha₂⟩
    have hAvoid' : ∀ S : Finset (Fin (n - 1)), S.card ≤ 2 → HasCycleAvoid G' S := by
      intro S hS
      obtain ⟨u, c, hc, hnav⟩ := hAvoid (S.image f) (Finset.card_image_le.trans hS)
      let liftW : Fin n → Fin (n - 1) := fun w =>
        if h : w ≠ v then eSub ⟨w, h⟩ else ⟨0, by omega⟩
      have hlift_f : ∀ w, w ≠ v → f (liftW w) = w := by
        intro w hw; dsimp only [f, liftW]; rw [dif_pos hw]; exact congr_arg Subtype.val (eSub.symm_apply_apply ⟨w, hw⟩)
      by_cases hvc : v ∈ c.support
      · obtain ⟨l, hlen, hnd, hch, hhead, ⟨b, hlast, hbv⟩, hmem⟩ := cycle_rotate_head hc hvc
        cases hl_eq : l with
        | nil => rw [hl_eq] at hhead; simp at hhead
        | cons v' t =>
          rw [hl_eq] at hlen hnd hch hhead hlast hmem
          simp only [List.head?_cons, Option.some.injEq] at hhead; subst v'
          cases ht_eq : t with
          | nil => rw [ht_eq] at hlen; simp at hlen
          | cons a r =>
            rw [ht_eq] at hlen hnd hch hlast hmem
            rw [List.isChain_cons_cons] at hch
            rw [List.nodup_cons] at hnd
            have hne_v : ∀ w ∈ a :: r, w ≠ v := fun w hw hEq => hnd.1 (hEq ▸ hw)
            have hba_xy : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
              have hab_ne : a ≠ b := by
                intro hEq; subst hEq
                have ha_in_r : a ∈ r := by
                  cases hr : r with
                  | nil => rw [hr] at hlen; simp at hlen
                  | cons s r' =>
                    rw [hr] at hlast
                    have : (v :: a :: s :: r').getLast? = some ((s :: r').getLast (List.cons_ne_nil s r')) := by
                      simp [List.getLast?_eq_some_getLast]
                    rw [hlast] at this
                    rw [Option.some.inj this]
                    exact List.getLast_mem (List.cons_ne_nil s r')
                exact (List.nodup_cons.mp hnd.2).1 ha_in_r
              rcases hv_only a hch.1 with rfl | rfl <;>
              rcases hv_only b hbv.symm with rfl | rfl
              · exact absurd rfl hab_ne
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact absurd rfl hab_ne
            have hlen_t : 3 ≤ (a :: r).length := by
              by_contra hlt; push Not at hlt
              have hlen2 : (a :: r).length = 2 := by
                simp only [List.length_cons] at hlen hlt ⊢; omega
              cases hr : r with
              | nil => rw [hr] at hlen2; simp at hlen2
              | cons b' r' =>
                cases hr' : r' with
                | cons _ _ => rw [hr, hr'] at hlen2; simp at hlen2
                | nil =>
                  rw [hr, hr'] at hlast hch
                  simp at hlast; subst b'
                  have habG : G.Adj a b := (List.isChain_cons_cons.mp hch.2).1
                  rcases hba_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hadj_xy habG
                  · exact hadj_xy habG.symm
            let lt' := (a :: r).map liftW
            have hlt'_nd : lt'.Nodup := by
              refine List.Nodup.map_on ?_ hnd.2
              intro p hp q hq hEq
              rw [← hlift_f p (hne_v p hp), ← hlift_f q (hne_v q hq), hEq]
            have hlt'_ch : lt'.IsChain G'.Adj :=
              isChain_map_on liftW hch.2 fun p hp q hq hpq =>
                Or.inl (by rw [hlift_f p (hne_v p hp), hlift_f q (hne_v q hq)]; exact hpq)
            have hlt'_last : lt'.getLast? = some (liftW b) := by
              have hl_ar : (a :: r).getLast? = some b := by simpa [List.getLast?_cons_cons] using hlast
              rw [List.getLast?_map, hl_ar]; rfl
            have hba_G' : G'.Adj (liftW b) (liftW a) := by
              have hlb : f (liftW b) = b := hlift_f b (hne_v b (List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hlast)))
              have hla : f (liftW a) = a := hlift_f a (hne_v a List.mem_cons_self)
              rcases hba_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr ⟨hlb, hla⟩)
              · exact Or.inr (Or.inl ⟨hlb, hla⟩)
            obtain ⟨c', hc', hmem'⟩ := cycle_of_list lt' (liftW a) (liftW b)
              (by rw [List.length_map]; exact hlen_t) hlt'_nd hlt'_ch (by simp [lt']) hlt'_last hba_G'
            refine ⟨liftW a, c', hc', fun z hz hzS => ?_⟩
            rw [hmem', List.mem_map] at hz
            rcases hz with ⟨w, hw, rfl⟩
            exact hnav w ((hmem w).mp (List.mem_cons_of_mem _ hw))
              (Finset.mem_image.mpr ⟨liftW w, hzS, hlift_f w (hne_v w hw)⟩)
      · obtain ⟨hlen, hnd, hch, hhead, ⟨b, hlast, hbu⟩, hmem⟩ := list_of_cycle hc
        have hne_v : ∀ w ∈ c.support.dropLast, w ≠ v := fun w hw hEq => hvc ((hmem _).mp (hEq ▸ hw))
        let l' := c.support.dropLast.map liftW
        have hl'_nd : l'.Nodup := by
          refine List.Nodup.map_on ?_ hnd
          intro p hp q hq hEq
          rw [← hlift_f p (hne_v p hp), ← hlift_f q (hne_v q hq), hEq]
        have hl'_ch : l'.IsChain G'.Adj :=
          isChain_map_on liftW hch fun p hp q hq hpq =>
            Or.inl (by rw [hlift_f p (hne_v p hp), hlift_f q (hne_v q hq)]; exact hpq)
        have hbu' : G'.Adj (liftW b) (liftW u) :=
          Or.inl (by
            rw [hlift_f b (hne_v b (List.mem_of_getLast? hlast)),
                hlift_f u (hne_v u (List.mem_of_head? hhead))]
            exact hbu)
        obtain ⟨c', hc', hmem'⟩ := cycle_of_list l' (liftW u) (liftW b)
          (by rw [List.length_map]; exact hlen) hl'_nd hl'_ch
          (by rw [List.head?_map, hhead]; rfl) (by rw [List.getLast?_map, hlast]; rfl) hbu'
        refine ⟨liftW u, c', hc', fun a ha haS => ?_⟩
        rw [hmem', List.mem_map] at ha
        rcases ha with ⟨w, hw, rfl⟩
        exact hnav w ((hmem w).mp hw) (Finset.mem_image.mpr ⟨liftW w, haS, hlift_f w (hne_v w hw)⟩)
    have hK' := ih G' hNo2' hAvoid'
    rcases hK' with h5 | h33
    · exact Or.inl (isSubdiv_of_suppress v x y hxv hyv hxy hvx hvy eSub G' (fun _ _ h => h) h5)
    · exact Or.inr (isSubdiv_of_suppress v x y hxv hyv hxy hvx hvy eSub G' (fun _ _ h => h) h33)

/-- Longest-path leaf lemma: if `B` is nonempty and contains no cycle of `G`, then there is a
maximal `G.Adj`-chain `l` in `B` whose head and last vertices each have at most 1 neighbor in `B`
(and 0 if `l.length = 1`). -/
lemma exists_maximal_path_in_acyclic {n : ℕ} {G : SimpleGraph (Fin n)}
    (B : Finset (Fin n)) (hBne : B.Nonempty)
    (hNoCyc : ∀ (u : Fin n) (c : G.Walk u u), c.IsCycle → ¬ ∀ w ∈ c.support, w ∈ B) :
    ∃ (l : List (Fin n)) (a b : Fin n),
      l.Nodup ∧ l.IsChain G.Adj ∧ (∀ w ∈ l, w ∈ B) ∧
      l.head? = some a ∧ l.getLast? = some b ∧
      (∀ w ∈ B, G.Adj a w → l.tail.head? = some w) ∧
      (∀ w ∈ B, G.Adj b w → l.reverse.tail.head? = some w) := by
  let P : ℕ → Prop := fun k => ∃ l : List (Fin n),
    l.length = k ∧ l.Nodup ∧ l.IsChain G.Adj ∧ ∀ w ∈ l, w ∈ B
  obtain ⟨b₀, hb₀⟩ := hBne
  have hP1 : P 1 := ⟨[b₀], rfl, List.nodup_singleton b₀, by simp, fun w hw => by simp at hw; exact hw ▸ hb₀⟩
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨b₀, hb₀⟩
  let M := Nat.findGreatest P B.card
  have hPM : P M := Nat.findGreatest_spec (P := P) (m := 1) hBpos hP1
  have hM_max : ∀ l : List (Fin n), l.Nodup → l.IsChain G.Adj → (∀ w ∈ l, w ∈ B) → l.length ≤ M := by
    intro l hnd hch hsub
    have hleB : l.length ≤ B.card := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card (fun w hw => hsub w (List.mem_toFinset.mp hw))
    exact Nat.le_findGreatest hleB ⟨l, rfl, hnd, hch, hsub⟩
  have hM1 : 1 ≤ M := Nat.le_findGreatest hBpos hP1
  obtain ⟨l, hlen, hnd, hch, hsub⟩ := hPM
  have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  let a := l.head hne
  let b := l.getLast hne
  have hhead : l.head? = some a := List.head?_eq_some_head hne
  have hlast : l.getLast? = some b := List.getLast?_eq_some_getLast hne
  have head_unique : ∀ (p : List (Fin n)) (u : Fin n),
      p.length = M → p.Nodup → p.IsChain G.Adj → (∀ w ∈ p, w ∈ B) →
      p.head? = some u → ∀ w ∈ B, G.Adj u w → p.tail.head? = some w := by
    intro p u hplen hpnd hpch hpsub hphead w hwB huw
    have hwp : w ∈ p := by
      by_contra hnot
      have hch' : (w :: p).IsChain G.Adj := by
        cases p with
        | nil => simp at hphead
        | cons x r =>
          simp only [List.head?_cons, Option.some.injEq] at hphead; subst x
          exact List.isChain_cons_cons.mpr ⟨huw.symm, hpch⟩
      have hnd' : (w :: p).Nodup := List.nodup_cons.mpr ⟨hnot, hpnd⟩
      have hsub' : ∀ z ∈ w :: p, z ∈ B := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hwB
        · exact hpsub z hz'
      have := hM_max (w :: p) hnd' hch' hsub'
      simp [hplen] at this
    cases hp : p with
    | nil => rw [hp] at hphead; simp at hphead
    | cons u' t =>
      rw [hp] at hphead hpnd hpch hpsub hwp
      simp only [List.head?_cons, Option.some.injEq] at hphead; subst u'
      cases ht : t with
      | nil =>
        rw [ht] at hwp; simp at hwp
        exact absurd hwp (G.ne_of_adj huw).symm
      | cons v r =>
        rw [ht] at hwp hpnd hpch hpsub
        simp only [List.tail_cons, List.head?_cons, Option.some.injEq]
        by_contra hne_wv
        have hwr : w ∈ r := by
          simp only [List.mem_cons] at hwp
          rcases hwp with rfl | rfl | hr
          · exact absurd rfl (G.ne_of_adj huw).symm
          · exact absurd rfl hne_wv
          · exact hr
        obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hwr
        let q := (u :: v :: r).take (i + 3)
        have hq_len : q.length = i + 3 := by
          simp [q, List.length_take]; omega
        have hq_nd : q.Nodup := hpnd.sublist (List.take_sublist _ _)
        have hq_ch : q.IsChain G.Adj := by
          have hsp := List.take_append_drop (i + 3) (u :: v :: r)
          rw [← hsp, List.isChain_append] at hpch; exact hpch.1
        have hq_h : q.head? = some u := by simp [q]
        have hq_ne : q ≠ [] := by intro h; rw [h] at hq_len; simp at hq_len
        have hq_l : q.getLast? = some w := by
          rw [List.getLast?_eq_some_getLast hq_ne, List.getLast_eq_getElem]
          congr 1
          simp only [q, hq_len, List.getElem_take]
          exact hri
        obtain ⟨c, hc, hmemc⟩ := cycle_of_list q u w (by omega) hq_nd hq_ch hq_h hq_l huw.symm
        exact hNoCyc u c hc fun z hz => hpsub z (List.mem_of_mem_take ((hmemc z).mp hz))
  refine ⟨l, a, b, hnd, hch, hsub, hhead, hlast,
    head_unique l a hlen hnd hch hsub hhead,
    head_unique l.reverse b (by simp [hlen]) (List.nodup_reverse.mpr hnd)
      (chain_reverse (fun h => h.symm) hch) (fun w hw => hsub w (List.mem_reverse.mp hw))
      (by rw [head?_reverse_eq_getLast?, hlast])⟩

lemma connected_after_del_le_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hNo2 : NoTwoDisjointCycles G)
    (hAvoid : ∀ S : Finset (Fin n), S.card ≤ 2 → HasCycleAvoid G S)
    (hmin : ∀ v : Fin n, 3 ≤ (G.neighborFinset v).card)
    (S A B : Finset (Fin n)) (hS : S.card ≤ 2)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hdisj : Disjoint A B)
    (hAB : A ∪ B = Finset.univ \ S) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  by_contra hno_edge
  push Not at hno_edge
  obtain ⟨u, c, hc, hnav⟩ := hAvoid S hS
  have hsub_AB : ∀ w ∈ c.support, w ∈ A ∪ B := by
    intro w hw; rw [hAB]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnav w hw⟩
  have hchain_split : ∀ (X Y : Finset (Fin n)), (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) →
      ∀ l : List (Fin n), l.IsChain G.Adj → (∀ w ∈ l, w ∈ X ∨ w ∈ Y) →
      (∀ w ∈ l, w ∈ X) ∨ (∀ w ∈ l, w ∈ Y) := by
    intro X Y hno l hch hXY
    induction l with
    | nil => left; simp
    | cons x t ih =>
      cases t with
      | nil =>
        rcases hXY x List.mem_cons_self with hx | hx
        · left; intro w hw; simp at hw; exact hw ▸ hx
        · right; intro w hw; simp at hw; exact hw ▸ hx
      | cons y r =>
        rw [List.isChain_cons_cons] at hch
        rcases ih hch.2 (fun w hw => hXY w (List.mem_cons_of_mem _ hw)) with hX | hY
        · left
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · rcases hXY w List.mem_cons_self with hx | hy
            · exact hx
            · exact absurd hch.1.symm (hno y (hX y List.mem_cons_self) w hy)
          · exact hX w hw'
        · right
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · rcases hXY w List.mem_cons_self with hx | hy
            · exact absurd hch.1 (hno w hx y (hY y List.mem_cons_self))
            · exact hy
          · exact hY w hw'
  have h_in_one : (∀ w ∈ c.support, w ∈ A) ∨ (∀ w ∈ c.support, w ∈ B) :=
    hchain_split A B hno_edge c.support (Walk.isChain_adj_support c)
      (fun w hw => Finset.mem_union.mp (hsub_AB w hw))
  -- Abstract the symmetric argument: given `c` in `X` and `Y` nonempty with no edge X-Y, derive False!
  have contra_side : ∀ (X Y : Finset (Fin n)),
      Y.Nonempty → Disjoint X Y → X ∪ Y = Finset.univ \ S →
      (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) →
      (∀ w ∈ c.support, w ∈ X) → False := by
    intro X Y hYne hXYdisj hXYunion hnoXY hcX
    have hY_acyc : ∀ (u' : Fin n) (c' : G.Walk u' u'), c'.IsCycle → ¬ ∀ w ∈ c'.support, w ∈ Y := by
      intro u' c' hc' hsubY
      obtain ⟨w, hw₁, hw₂⟩ := hNo2 u u' c c' hc hc'
      exact Finset.disjoint_left.mp hXYdisj (hcX w hw₁) (hsubY w hw₂)
    obtain ⟨l, a, b, hnd, hch, hsubY, hhead, hlast, hdegA, hdegB⟩ :=
      exists_maximal_path_in_acyclic Y hYne hY_acyc
    have hnbr_in : ∀ y ∈ Y, ∀ w, G.Adj y w → w ∈ Y ∨ w ∈ S := by
      intro y hy w hyw
      by_cases hwS : w ∈ S
      · exact Or.inr hwS
      · have hwXY : w ∈ X ∪ Y := by rw [hXYunion]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩
        rcases Finset.mem_union.mp hwXY with hwX | hwY
        · exact absurd hyw.symm (hnoXY w hwX y hy)
        · exact Or.inl hwY
    have haY : a ∈ Y := hsubY a (List.mem_of_head? hhead)
    have hbY : b ∈ Y := hsubY b (List.mem_of_getLast? hlast)
    by_cases hlen1 : l.length ≤ 1
    · have htail_nil : l.tail = [] := by cases l with | nil => rfl | cons _ t => cases t <;> simp at hlen1 ⊢
      have hNsub : G.neighborFinset a ⊆ S := by
        intro w hw
        rw [mem_neighborFinset] at hw
        rcases hnbr_in a haY w hw with hwY | hwS
        · have := hdegA w hwY hw; rw [htail_nil] at this; simp at this
        · exact hwS
      have := (hmin a).trans (Finset.card_le_card hNsub)
      omega
    · push Not at hlen1
      have hab : a ≠ b := by
        intro hEq; subst hEq
        cases hl_eq : l with
        | nil => rw [hl_eq] at hlen1; simp at hlen1
        | cons x t =>
          rw [hl_eq] at hlen1 hnd hhead hlast
          simp only [List.head?_cons, Option.some.injEq] at hhead; subst x
          cases t with
          | nil => simp at hlen1
          | cons y r =>
            rw [List.nodup_cons] at hnd
            have : (a :: y :: r).getLast? = some ((y :: r).getLast (List.cons_ne_nil y r)) := by
              simp [List.getLast?_eq_some_getLast]
            rw [hlast] at this
            exact hnd.1 (Option.some.inj this.symm ▸ List.getLast_mem (List.cons_ne_nil y r))
      -- Every vertex in S is adjacent to BOTH a and b (since deg ≥ 3, ≤ 1 nbr in Y, |S| ≤ 2)!
      have hS_adj : ∀ y ∈ Y, (∃ z, ∀ w ∈ Y, G.Adj y w → w = z) →
          S.card = 2 ∧ ∀ s ∈ S, G.Adj y s := by
        intro y hy ⟨z, hz⟩
        have hNsub : G.neighborFinset y ⊆ insert z S := by
          intro w hw
          rw [mem_neighborFinset] at hw
          rcases hnbr_in y hy w hw with hwY | hwS
          · rw [hz w hwY hw]; exact Finset.mem_insert_self z S
          · exact Finset.mem_insert_of_mem hwS
        have hcard_le : (G.neighborFinset y).card ≤ (insert z S).card := Finset.card_le_card hNsub
        have hcard_ins : (insert z S).card ≤ S.card + 1 := Finset.card_insert_le z S
        have hS2 : S.card = 2 := by have := hmin y; omega
        have hcard_eq : (G.neighborFinset y).card = (insert z S).card := by have := hmin y; omega
        have hEq_set : G.neighborFinset y = insert z S :=
          Finset.eq_of_subset_of_card_le hNsub (le_of_eq hcard_eq.symm)
        refine ⟨hS2, fun s hs => ?_⟩
        exact (mem_neighborFinset G y s).mp (by rw [hEq_set]; exact Finset.mem_insert_of_mem hs)
      have ha_ex : ∃ z, ∀ w ∈ Y, G.Adj a w → w = z := by
        cases ht : l.tail with
        | nil => exact ⟨a, fun w hw haw => by have := hdegA w hw haw; rw [ht] at this; simp at this⟩
        | cons z _ => exact ⟨z, fun w hw haw => by have := hdegA w hw haw; rw [ht] at this; simp at this; exact this.symm⟩
      have hb_ex : ∃ z, ∀ w ∈ Y, G.Adj b w → w = z := by
        cases ht : l.reverse.tail with
        | nil => exact ⟨b, fun w hw hbw => by have := hdegB w hw hbw; rw [ht] at this; simp at this⟩
        | cons z _ => exact ⟨z, fun w hw hbw => by have := hdegB w hw hbw; rw [ht] at this; simp at this; exact this.symm⟩
      obtain ⟨hS2, haS⟩ := hS_adj a haY ha_ex
      obtain ⟨_, hbS⟩ := hS_adj b hbY hb_ex
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hs_not_Y : s ∉ Y := by
        intro hsY
        have : s ∈ X ∪ Y := Finset.mem_union_right X hsY
        rw [hXYunion] at this; exact (Finset.mem_sdiff.mp this).2 hs
      have hs_not_l : s ∉ l := fun h => hs_not_Y (hsubY s h)
      have hch_sl : (s :: l).IsChain G.Adj := by
        cases hl_eq : l with
        | nil => rw [hl_eq] at hhead; simp at hhead
        | cons a' r =>
          rw [hl_eq] at hhead hch
          simp only [List.head?_cons, Option.some.injEq] at hhead; subst a'
          exact List.isChain_cons_cons.mpr ⟨(haS s hs).symm, hch⟩
      have hlast_sl : (s :: l).getLast? = some b := by
        have hl_ne : l ≠ [] := by intro h; rw [h] at hlen1; simp at hlen1
        rw [List.getLast?_cons_of_ne_nil hl_ne, hlast]
      obtain ⟨c₂, hc₂, hmem₂⟩ := cycle_of_list (s :: l) s b (by simp; omega)
        (List.nodup_cons.mpr ⟨hs_not_l, hnd⟩) hch_sl rfl hlast_sl (hbS s hs)
      obtain ⟨w, hw₁, hw₂⟩ := hNo2 u s c c₂ hc hc₂
      rw [hmem₂, List.mem_cons] at hw₂
      rcases hw₂ with rfl | hwl
      · exact hnav w hw₁ hs
      · exact Finset.disjoint_left.mp hXYdisj (hcX w hw₁) (hsubY w hwl)
  rcases h_in_one with hcA | hcB
  · exact contra_side A B hBne hdisj hAB hno_edge hcA
  · exact contra_side B A hAne hdisj.symm (by rw [Finset.union_comm]; exact hAB)
      (fun b hb a ha hba => hno_edge a ha b hb hba.symm) hcB

lemma hasKuratowski_of_card_five {G : SimpleGraph (Fin 5)}
    (hAvoid : ∀ S : Finset (Fin 5), S.card ≤ 2 → HasCycleAvoid G S) :
    HasKuratowski G := by
  have htop : ∀ x y : Fin 5, x ≠ y → G.Adj x y := by
    intro x y hxy
    have hrest : (Finset.univ \ ({x, y} : Finset (Fin 5))).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, Finset.card_pair hxy]
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({x, y} : Finset (Fin 5))).card)
    have hzx : z ≠ x := by intro h; subst h; simp at hz
    have hzy : z ≠ y := by intro h; subst h; simp at hz
    let S : Finset (Fin 5) := Finset.univ \ {x, y, z}
    have hS : S.card ≤ 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
      have h3 : ({x, y, z} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
            Finset.card_insert_of_notMem (by simp [hzy.symm]), Finset.card_singleton]
      omega
    obtain ⟨u, c, hc, hnav⟩ := hAvoid S hS
    obtain ⟨hlen, hnd, _, _, _, hmem⟩ := list_of_cycle hc
    have hsub : c.support.dropLast.toFinset ⊆ {x, y, z} := by
      intro w hw; rw [List.mem_toFinset] at hw
      have hwn := hnav w ((hmem w).mp hw)
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hwn
      exact hwn
    have hcard_eq : c.support.dropLast.toFinset.card = 3 := by
      have hge : 3 ≤ c.support.dropLast.toFinset.card := by
        rw [List.toFinset_card_of_nodup hnd]; exact hlen
      have hle : c.support.dropLast.toFinset.card ≤ ({x, y, z} : Finset (Fin 5)).card :=
        Finset.card_le_card hsub
      have h3 : ({x, y, z} : Finset (Fin 5)).card ≤ 3 := by
        calc ({x, y, z} : Finset (Fin 5)).card ≤ ({y, z} : Finset (Fin 5)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := by gcongr; exact Finset.card_le_two
      omega
    have heq_set : c.support.dropLast.toFinset = {x, y, z} :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [hcard_eq, Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
            Finset.card_insert_of_notMem (by simp [hzy.symm]), Finset.card_singleton])
    have hx_in : x ∈ c.support := (hmem x).mp (List.mem_toFinset.mp (by rw [heq_set]; simp))
    obtain ⟨a₁, a₂, ha12, ha₁, ha₂, hxa₁, hxa₂⟩ := cycle_vertex_two_neighbors hc hx_in
    have ha₁_in : a₁ ∈ ({x, y, z} : Finset (Fin 5)) := hsub (List.mem_toFinset.mpr ((hmem a₁).mpr ha₁))
    have ha₂_in : a₂ ∈ ({x, y, z} : Finset (Fin 5)) := hsub (List.mem_toFinset.mpr ((hmem a₂).mpr ha₂))
    have ha₁_ne : a₁ ≠ x := (G.ne_of_adj hxa₁).symm
    have ha₂_ne : a₂ ≠ x := (G.ne_of_adj hxa₂).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁_in ha₂_in
    rcases ha₁_in with rfl | rfl | rfl
    · exact absurd rfl ha₁_ne
    · exact hxa₁
    · rcases ha₂_in with rfl | rfl | rfl
      · exact absurd rfl ha₂_ne
      · exact hxa₂
      · exact absurd rfl ha12
  refine Or.inl ⟨Equiv.refl (Fin 5) |>.toEmbedding, fun e => [e.val.1, e.val.2], ?_, ?_, ?_⟩
  · intro e
    refine ⟨by simp [List.isChain_cons_cons, htop _ _ e.2.1.ne],
      by simp [e.2.1.ne], rfl, rfl⟩
  · intro e v hv; simp at hv
  · intro e₁ e₂ _; simp

/-! ### Part 4C: Components, First-Hit Paths, Path Slicing, and `K4`-Subdivision -/

/-- Slice `l[i..j]` inclusive (`(l.take (j + 1)).drop i`). -/
def listSlice {α : Type*} (l : List α) (i j : ℕ) : List α :=
  (l.take (j + 1)).drop i

lemma listSlice_length {α : Type*} (l : List α) {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    (listSlice l i j).length = j + 1 - i := by
  simp [listSlice, List.length_drop, List.length_take_of_le (by omega : j + 1 ≤ l.length)]

lemma listSlice_getElem {α : Type*} (l : List α) {i j k : ℕ}
    (hij : i ≤ j) (hj : j < l.length) (hk : k < (listSlice l i j).length) :
    (listSlice l i j)[k] = l[i + k]'(by rw [listSlice_length l hij hj] at hk; omega) := by
  simp [listSlice, List.getElem_drop, List.getElem_take]

lemma listSlice_mem_iff {α : Type*} (l : List α) {i j : ℕ} (hij : i ≤ j) (hj : j < l.length)
    (x : α) : x ∈ listSlice l i j ↔ ∃ k, i ≤ k ∧ k ≤ j ∧ ∃ hk : k < l.length, l[k]'hk = x := by
  constructor
  · intro hx
    obtain ⟨m, hm, hmx⟩ := List.getElem_of_mem hx
    rw [listSlice_getElem l hij hj hm] at hmx
    rw [listSlice_length l hij hj] at hm
    exact ⟨i + m, by omega, by omega, by omega, hmx⟩
  · rintro ⟨k, hki, hkj, hk, rfl⟩
    have hm : k - i < (listSlice l i j).length := by rw [listSlice_length l hij hj]; omega
    have heq : (listSlice l i j)[k - i]'hm = l[k]'hk := by
      rw [listSlice_getElem l hij hj hm]; congr 1; omega
    rw [← heq]
    exact List.getElem_mem hm

lemma listSlice_nodup {α : Type*} {l : List α} (hnd : l.Nodup) (i j : ℕ) :
    (listSlice l i j).Nodup :=
  (hnd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)

lemma listSlice_isChain {α : Type*} {R : α → α → Prop} {l : List α} (hch : l.IsChain R)
    (i j : ℕ) : (listSlice l i j).IsChain R := by
  have h1 : (l.take (j + 1)).IsChain R := by
    have hsp := List.take_append_drop (j + 1) l
    rw [← hsp, List.isChain_append] at hch; exact hch.1
  have hsp2 := List.take_append_drop i (l.take (j + 1))
  rw [← hsp2, List.isChain_append] at h1; exact h1.2.1

lemma listSlice_head? {α : Type*} (l : List α) {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    (listSlice l i j).head? = some (l[i]'(by omega)) := by
  have hlen : 0 < (listSlice l i j).length := by rw [listSlice_length l hij hj]; omega
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen, listSlice_getElem l hij hj hlen]
  simp

lemma listSlice_getLast? {α : Type*} (l : List α) {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    (listSlice l i j).getLast? = some (l[j]'hj) := by
  have hlen := listSlice_length l hij hj
  have hne : listSlice l i j ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem, listSlice_getElem l hij hj (by omega)]
  congr 2; omega

lemma listSlice_mem_tail_dropLast_iff {α : Type*} {l : List α} (hnd : l.Nodup)
    {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) (x : α) :
    x ∈ (listSlice l i j).tail.dropLast ↔
      ∃ k, i < k ∧ k < j ∧ ∃ hk : k < l.length, l[k]'hk = x := by
  constructor
  · intro hx
    have hmem := mem_of_mem_tail_dropLast hx
    obtain ⟨k, hki, hkj, hk, rfl⟩ := (listSlice_mem_iff l hij hj x).mp hmem
    have hnd_s := listSlice_nodup hnd i j
    have hne_i : k ≠ i := by
      intro hEq; subst hEq
      have hh := listSlice_head? l hij hj
      cases hs : listSlice l k j with
      | nil => rw [hs] at hh; simp at hh
      | cons z r =>
        rw [hs] at hh hnd_s hx
        simp only [List.head?_cons, Option.some.injEq] at hh
        rw [List.nodup_cons] at hnd_s
        simp only [List.tail_cons] at hx
        exact hnd_s.1 (hh ▸ List.mem_of_mem_dropLast hx)
    have hne_j : k ≠ j := by
      intro hEq; subst hEq
      have hl := listSlice_getLast? l hij hj
      have hne_s : listSlice l i k ≠ [] := by
        intro h; rw [h] at hl; simp at hl
      have hlast_eq : (listSlice l i k).getLast hne_s = l[k]'hk := by
        rw [List.getLast?_eq_some_getLast hne_s] at hl; exact Option.some.inj hl
      have hsp := List.dropLast_append_getLast hne_s
      rw [hlast_eq] at hsp
      rw [← hsp, List.nodup_append] at hnd_s
      have hdl : l[k]'hk ∈ (listSlice l i k).dropLast := by
        cases hs : listSlice l i k with
        | nil => exact absurd hs hne_s
        | cons z r =>
          rw [hs] at hx
          cases r with
          | nil => simp at hx
          | cons w r' =>
            simp only [List.tail_cons] at hx
            simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil w r'), hx]
      exact hnd_s.2.2 _ hdl _ (List.mem_singleton_self _) rfl
    exact ⟨k, by omega, by omega, hk, rfl⟩
  · rintro ⟨k, hki, hkj, hk, rfl⟩
    have hmem : l[k]'hk ∈ listSlice l i j :=
      (listSlice_mem_iff l hij hj _).mpr ⟨k, by omega, by omega, hk, rfl⟩
    have hne_a : l[k]'hk ≠ l[i]'(by omega) := fun h => by
      have h1 : k = i := congr_arg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨k, hk⟩) (a₂ := ⟨i, by omega⟩) h)
      omega
    have hne_b : l[k]'hk ≠ l[j]'hj := fun h => by
      have h1 : k = j := congr_arg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨k, hk⟩) (a₂ := ⟨j, hj⟩) h)
      omega
    exact list_mem_tail_dropLast_of_mem (listSlice_head? l hij hj) (listSlice_getLast? l hij hj)
      hmem hne_a hne_b

/-- Connected component of `r` inside induced subgraph on `U`. -/
noncomputable def compIn {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (r : Fin n) (hr : r ∈ U) : Finset (Fin n) :=
  U.filter fun w => ∃ hw : w ∈ U, (G.induce (U : Set (Fin n))).Reachable ⟨r, hr⟩ ⟨w, hw⟩

lemma mem_compIn_self {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    {r : Fin n} (hr : r ∈ U) : r ∈ compIn G U r hr := by
  simp [compIn, hr]

lemma compIn_subset {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    {r : Fin n} (hr : r ∈ U) : compIn G U r hr ⊆ U :=
  Finset.filter_subset _ _

lemma compIn_closed {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    {r : Fin n} (hr : r ∈ U) {u v : Fin n} (hu : u ∈ compIn G U r hr)
    (hv : v ∈ U) (hadj : G.Adj u v) : v ∈ compIn G U r hr := by
  simp only [compIn, Finset.mem_filter] at hu ⊢
  obtain ⟨_, huU, hreach⟩ := hu
  exact ⟨hv, hv, hreach.trans (Adj.reachable hadj)⟩

lemma compIn_path {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    {r : Fin n} (hr : r ∈ U) {u v : Fin n}
    (hu : u ∈ compIn G U r hr) (hv : v ∈ compIn G U r hr) :
    ∃ l : List (Fin n), l.Nodup ∧ l.IsChain G.Adj ∧
      (∀ w ∈ l, w ∈ compIn G U r hr) ∧ l.head? = some u ∧ l.getLast? = some v := by
  simp only [compIn, Finset.mem_filter] at hu hv
  obtain ⟨_, huU, hru⟩ := hu
  obtain ⟨_, hvU, hrv⟩ := hv
  obtain ⟨w⟩ := hru.symm.trans hrv
  let p := w.toPath
  let l := p.1.support.map Subtype.val
  refine ⟨l, p.2.support_nodup.map Subtype.val_injective, ?_, ?_, ?_, ?_⟩
  · exact List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) (Walk.isChain_adj_support p.1)
  · intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨⟨y, hyU⟩, hy_sup, rfl⟩
    simp only [compIn, Finset.mem_filter]
    refine ⟨hyU, hyU, hru.trans ?_⟩
    exact (p.1.takeUntil ⟨y, hyU⟩ hy_sup).reachable
  · have hne : p.1.support ≠ [] := Walk.support_ne_nil p.1
    have hh : p.1.support.head? = some ⟨u, huU⟩ := by
      rw [List.head?_eq_some_head hne, Walk.head_support]
    rw [List.head?_map, hh]; rfl
  · have hne : p.1.support ≠ [] := Walk.support_ne_nil p.1
    have hl : p.1.support.getLast? = some ⟨v, hvU⟩ := by
      rw [List.getLast?_eq_some_getLast hne, Walk.getLast_support]
    rw [List.getLast?_map, hl]; rfl

/-- Given a `Nodup` `G.Adj`-chain `l` starting at `s` that hits `Target`, truncate at its first
vertex in `Target`. -/
lemma hit_first_in_target {n : ℕ} {G : SimpleGraph (Fin n)} (l : List (Fin n)) (s : Fin n)
    (Target : Finset (Fin n)) (hnd : l.Nodup) (hch : l.IsChain G.Adj) (hh : l.head? = some s)
    (hhit : ∃ x ∈ l, x ∈ Target) :
    ∃ (q : List (Fin n)) (x : Fin n),
      q.Nodup ∧ q.IsChain G.Adj ∧ (∀ w ∈ q, w ∈ l) ∧
      q.head? = some s ∧ q.getLast? = some x ∧ x ∈ Target ∧
      ∀ w ∈ q.dropLast, w ∉ Target := by
  have hex : ∃ i : ℕ, ∃ hi : i < l.length, l[i]'hi ∈ Target := by
    obtain ⟨x, hxl, hxT⟩ := hhit
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxl
    exact ⟨i, hi, hxT⟩
  let i0 := Nat.find hex
  obtain ⟨hi0, hl0T⟩ := Nat.find_spec hex
  have hmin : ∀ k < i0, ∀ hk : k < l.length, l[k]'hk ∉ Target := fun k hk hkl hT =>
    Nat.find_min hex hk ⟨hkl, hT⟩
  let q := listSlice l 0 i0
  refine ⟨q, l[i0]'hi0, listSlice_nodup hnd 0 i0, listSlice_isChain hch 0 i0, ?_, ?_, ?_, hl0T, ?_⟩
  · intro w hw
    obtain ⟨k, _, _, hk, rfl⟩ := (listSlice_mem_iff l (Nat.zero_le i0) hi0 w).mp hw
    exact List.getElem_mem hk
  · rw [listSlice_head? l (Nat.zero_le i0) hi0]
    have : l.head? = some (l[0]'(by omega)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rw [← this, hh]
  · exact listSlice_getLast? l (Nat.zero_le i0) hi0
  · intro w hw
    have hw_mem := List.mem_of_mem_dropLast hw
    obtain ⟨k, _, hki, hk, rfl⟩ := (listSlice_mem_iff l (Nat.zero_le i0) hi0 w).mp hw_mem
    have hkne : k ≠ i0 := by
      intro hEq; subst k
      have hnd_q : q.Nodup := listSlice_nodup hnd 0 i0
      have hne_q : q ≠ [] := by
        intro h; have hlen_q : q.length = i0 + 1 - 0 := listSlice_length l (Nat.zero_le i0) hi0
        rw [h] at hlen_q; simp at hlen_q
      have hlast_q : q.getLast hne_q = l[i0]'hi0 := by
        have := listSlice_getLast? l (Nat.zero_le i0) hi0
        rw [List.getLast?_eq_some_getLast hne_q] at this; exact Option.some.inj this
      have hsp := List.dropLast_append_getLast hne_q
      rw [hlast_q] at hsp
      rw [← hsp, List.nodup_append] at hnd_q
      exact hnd_q.2.2 _ hw _ (List.mem_singleton_self _) rfl
    exact hmin k (by omega) hk

/-- Complete graph `K₄` on `Fin 4`. -/
def K4 : SimpleGraph (Fin 4) := ⊤

lemma exists_K4_subdiv_ham {n : ℕ} {G : SimpleGraph (Fin n)} (hn6 : 6 ≤ n)
    (hNo2 : NoTwoDisjointCycles G)
    (hAvoid : ∀ S : Finset (Fin n), S.card ≤ 2 → HasCycleAvoid G S)
    (hmin : ∀ v : Fin n, 3 ≤ (G.neighborFinset v).card)
    (L : List (Fin n)) (hlenL : 3 ≤ L.length) (hndL : L.Nodup) (hchL : L.IsChain G.Adj)
    (hwrap : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)))
    (hHam : L.length = n) :
    IsSubdiv K4 G := by
  have hL_inj : ∀ i j (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj → i = j := by
    intro i j hi hj hEq
    exact congr_arg Fin.val ((List.nodup_iff_injective_getElem.mp hndL) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hEq)
  have hL_card : L.toFinset.card = L.length := List.toFinset_card_of_nodup hndL
  have hL_univ : L.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hL_card, hHam, Fintype.card_fin])
  have hchord_ex : ∃ k : ℕ, 2 ≤ k ∧ k + 2 ≤ L.length ∧ ∃ hk : k < L.length,
      G.Adj (L[0]'(by omega)) (L[k]'hk) := by
    have hN3 := hmin (L[0]'(by omega))
    have hbad : ({L[1]'(by omega), L[L.length - 1]'(by omega)} : Finset (Fin n)).card ≤ 2 :=
      Finset.card_le_two
    have hdiff_pos : 0 < (G.neighborFinset (L[0]'(by omega)) \
        {L[1]'(by omega), L[L.length - 1]'(by omega)}).card := by
      have := Finset.card_sdiff_add_card_inter (G.neighborFinset (L[0]'(by omega)))
        {L[1]'(by omega), L[L.length - 1]'(by omega)}
      have hint : (G.neighborFinset (L[0]'(by omega)) ∩
          {L[1]'(by omega), L[L.length - 1]'(by omega)}).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hbad
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    have hwL : w ∈ L := List.mem_toFinset.mp (by rw [hL_univ]; exact Finset.mem_univ w)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwL
    have hk0 : k ≠ 0 := fun h => by subst h; exact G.loopless.irrefl _ hw.1
    have hk1 : k ≠ 1 := fun h => hw.2.1 (by congr 1)
    have hkl : k ≠ L.length - 1 := fun h => hw.2.2 (by congr 1)
    exact ⟨k, by omega, by omega, hk, hw.1⟩
  obtain ⟨k, hk2, hk_hi, hk, h0k⟩ := hchord_ex
  let S : Finset (Fin n) := {L[0]'(by omega), L[k]'hk}
  let A : Finset (Fin n) := (listSlice L 1 (k - 1)).toFinset
  let B : Finset (Fin n) := (listSlice L (k + 1) (L.length - 1)).toFinset
  have hAne : A.Nonempty := ⟨L[1]'(by omega), List.mem_toFinset.mpr
    ((listSlice_mem_iff L (by omega) (by omega) _).mpr ⟨1, le_rfl, by omega, by omega, rfl⟩)⟩
  have hBne : B.Nonempty := ⟨L[k + 1]'(by omega), List.mem_toFinset.mpr
    ((listSlice_mem_iff L (by omega) (by omega) _).mpr ⟨k + 1, le_rfl, by omega, by omega, rfl⟩)⟩
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    rw [List.mem_toFinset, listSlice_mem_iff L (by omega) (by omega)] at hwA
    rw [List.mem_toFinset, listSlice_mem_iff L (by omega) (by omega)] at hwB
    rcases hwA with ⟨i₁, hi₁_lo, hi₁_hi, hi₁, rfl⟩
    rcases hwB with ⟨i₂, hi₂_lo, hi₂_hi, hi₂, hEq⟩
    have := hL_inj i₂ i₁ hi₂ hi₁ hEq; omega
  have hAB_eq : A ∪ B = Finset.univ \ S := by
    ext w
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, S,
      Finset.mem_insert, Finset.mem_singleton, not_or, A, B, List.mem_toFinset,
      listSlice_mem_iff L (by omega : 1 ≤ k - 1) (by omega : k - 1 < L.length),
      listSlice_mem_iff L (by omega : k + 1 ≤ L.length - 1) (by omega : L.length - 1 < L.length)]
    constructor
    · rintro (⟨i, hi1, hi2, hi, rfl⟩ | ⟨j, hj1, hj2, hj, rfl⟩)
      · exact ⟨fun h => by have := hL_inj i 0 hi (by omega) h; omega,
               fun h => by have := hL_inj i k hi hk h; omega⟩
      · exact ⟨fun h => by have := hL_inj j 0 hj (by omega) h; omega,
               fun h => by have := hL_inj j k hj hk h; omega⟩
    · rintro ⟨hw0, hwk⟩
      have hwL : w ∈ L := List.mem_toFinset.mp (by rw [hL_univ]; exact Finset.mem_univ w)
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hwL
      have hm0 : m ≠ 0 := fun h => hw0 (by congr 1)
      have hmk : m ≠ k := fun h => hwk (by congr 1)
      by_cases hlt : m < k
      · exact Or.inl ⟨m, by omega, by omega, hm, rfl⟩
      · exact Or.inr ⟨m, by omega, by omega, hm, rfl⟩
  obtain ⟨a, haA, b, hbB, hab⟩ := connected_after_del_le_two hNo2 hAvoid hmin S A B
    Finset.card_le_two hAne hBne hAB_disj hAB_eq
  rw [List.mem_toFinset, listSlice_mem_iff L (by omega) (by omega)] at haA
  rw [List.mem_toFinset, listSlice_mem_iff L (by omega) (by omega)] at hbB
  rcases haA with ⟨i, hi1, hi2, hi, rfl⟩
  rcases hbB with ⟨j, hj1, hj2, hj, rfl⟩
  -- Now 0 < i < k < j < L.length, with chords L[0]~L[k] and L[i]~L[j]!
  let idx4 : Fin 4 → ℕ := ![0, i, k, j]
  have hidx4_lt : ∀ t : Fin 4, idx4 t < L.length := by
    intro t; fin_cases t <;> dsimp [idx4] <;> omega
  have hidx4_inj : Function.Injective idx4 := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp [idx4] at h ⊢ <;> omega
  let φ : Fin 4 ↪ Fin n :=
    ⟨fun t => L[idx4 t]'(hidx4_lt t), fun a b h => hidx4_inj (hL_inj _ _ _ _ h)⟩
  -- Build the 6 paths of K4:
  -- (0,1): listSlice L 0 i
  -- (1,2): listSlice L i k
  -- (2,3): listSlice L k j
  -- (0,3): L[0] :: (listSlice L j (L.length - 1)).reverse
  -- (0,2): [L[0], L[k]]
  -- (1,3): [L[i], L[j]]
  let p03 : List (Fin n) := (L[0]'(by omega)) :: (listSlice L j (L.length - 1)).reverse
  let P : Edge K4 → List (Fin n) := fun e =>
    if e.val = (0, 1) then listSlice L 0 i
    else if e.val = (1, 2) then listSlice L i k
    else if e.val = (2, 3) then listSlice L k j
    else if e.val = (0, 3) then p03
    else if e.val = (0, 2) then [L[0]'(by omega), L[k]'hk]
    else [L[i]'hi, L[j]'hj]
  have hp03_ch : p03.IsChain G.Adj := by
    have hrev_ch : (listSlice L j (L.length - 1)).reverse.IsChain G.Adj :=
      chain_reverse (fun h => h.symm) (listSlice_isChain hchL j (L.length - 1))
    have hrev_h : (listSlice L j (L.length - 1)).reverse.head? = some (L[L.length - 1]'(by omega)) := by
      rw [head?_reverse_eq_getLast?, listSlice_getLast? L (by omega) (by omega)]
    cases hr : (listSlice L j (L.length - 1)).reverse with
    | nil => rw [hr] at hrev_h; simp at hrev_h
    | cons z rest =>
      rw [hr] at hrev_h hrev_ch
      simp only [List.head?_cons, Option.some.injEq] at hrev_h; subst z
      simp only [p03, hr, List.isChain_cons_cons]
      exact ⟨hwrap.symm, hrev_ch⟩
  have hp03_nd : p03.Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, List.nodup_reverse.mpr (listSlice_nodup hndL j (L.length - 1))⟩
    rw [List.mem_reverse, listSlice_mem_iff L (by omega) (by omega)] at hmem
    rcases hmem with ⟨m, hm1, _, hm, hEq⟩
    have := hL_inj m 0 hm (by omega) hEq; omega
  have hp03_last : p03.getLast? = some (L[j]'hj) := by
    have hne_rev : (listSlice L j (L.length - 1)).reverse ≠ [] := by
      intro h; have := listSlice_length L (by omega : j ≤ L.length - 1) (by omega : L.length - 1 < L.length)
      have h1 : (listSlice L j (L.length - 1)).length = 0 := by simpa using congr_arg List.length h
      omega
    rw [List.getLast?_cons_of_ne_nil hne_rev, getLast?_reverse_eq_head?, listSlice_head? L (by omega) (by omega)]
  have hp03_mid : ∀ v, v ∈ p03.tail.dropLast ↔
      ∃ m, j < m ∧ m < L.length ∧ ∃ hm : m < L.length, L[m]'hm = v := by
    intro v
    have htail_p03 : p03.tail = (listSlice L j (L.length - 1)).reverse := rfl
    rw [htail_p03]
    constructor
    · intro hv
      have hv_rev : v ∈ (listSlice L j (L.length - 1)).reverse := List.mem_of_mem_dropLast hv
      rw [List.mem_reverse, listSlice_mem_iff L (by omega) (by omega)] at hv_rev
      rcases hv_rev with ⟨m, hm1, hm2, hm, rfl⟩
      have hmj : m ≠ j := by
        intro hEq; subst hEq
        have hnd_r := List.nodup_reverse.mpr (listSlice_nodup hndL m (L.length - 1))
        have hne_r : (listSlice L m (L.length - 1)).reverse ≠ [] := by
          intro h; have := listSlice_length L (by omega : m ≤ L.length - 1) (by omega)
          have h1 : (listSlice L m (L.length - 1)).length = 0 := by simpa using congr_arg List.length h
          omega
        have hlast_r : (listSlice L m (L.length - 1)).reverse.getLast hne_r = L[m]'hm := by
          have := (getLast?_reverse_eq_head? (listSlice L m (L.length - 1))).trans
            (listSlice_head? L (by omega) (by omega))
          rw [List.getLast?_eq_some_getLast hne_r] at this; exact Option.some.inj this
        have hsp := List.dropLast_append_getLast hne_r
        rw [hlast_r] at hsp
        rw [← hsp, List.nodup_append] at hnd_r
        exact hnd_r.2.2 _ hv _ (List.mem_singleton_self _) rfl
      exact ⟨m, by omega, hm, hm, rfl⟩
    · rintro ⟨m, hm1, _, hm, rfl⟩
      have hmem_r : L[m]'hm ∈ (listSlice L j (L.length - 1)).reverse :=
        List.mem_reverse.mpr ((listSlice_mem_iff L (by omega) (by omega) _).mpr ⟨m, by omega, by omega, hm, rfl⟩)
      have hne_r : (listSlice L j (L.length - 1)).reverse ≠ [] := by
        intro h; have := listSlice_length L (by omega : j ≤ L.length - 1) (by omega)
        have h1 : (listSlice L j (L.length - 1)).length = 0 := by simpa using congr_arg List.length h
        omega
      have hlast_r : (listSlice L j (L.length - 1)).reverse.getLast hne_r = L[j]'hj := by
        have := (getLast?_reverse_eq_head? (listSlice L j (L.length - 1))).trans
          (listSlice_head? L (by omega) (by omega))
        rw [List.getLast?_eq_some_getLast hne_r] at this; exact Option.some.inj this
      have hsp := List.dropLast_append_getLast hne_r
      rw [hlast_r] at hsp
      rw [← hsp, List.mem_append, List.mem_singleton] at hmem_r
      rcases hmem_r with hdl | hEq
      · exact hdl
      · exfalso; have := hL_inj m j hm hj hEq; omega
  -- Index characterization of every P e interior:
  have hmid_idx : ∀ (e : Edge K4) (v : Fin n), v ∈ (P e).tail.dropLast →
      ∃ m, ∃ hm : m < L.length, L[m]'hm = v ∧
        ((e.val = (0, 1) ∧ 0 < m ∧ m < i) ∨
         (e.val = (1, 2) ∧ i < m ∧ m < k) ∨
         (e.val = (2, 3) ∧ k < m ∧ m < j) ∨
         (e.val = (0, 3) ∧ j < m ∧ m < L.length)) := by
    intro e v hv
    rcases e with ⟨⟨a, b⟩, hlt, _⟩
    fin_cases a <;> fin_cases b <;> simp at hlt
    · simp [P] at hv
      obtain ⟨m, h1, h2, hm, rfl⟩ := (listSlice_mem_tail_dropLast_iff hndL (by omega) (by omega) v).mp hv
      exact ⟨m, hm, rfl, Or.inl ⟨rfl, h1, h2⟩⟩
    · simp [P] at hv
    · simp [P] at hv
      obtain ⟨m, h1, h2, hm, rfl⟩ := (hp03_mid v).mp hv
      exact ⟨m, hm, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, h1, h2⟩))⟩
    · simp [P] at hv
      obtain ⟨m, h1, h2, hm, rfl⟩ := (listSlice_mem_tail_dropLast_iff hndL (by omega) (by omega) v).mp hv
      exact ⟨m, hm, rfl, Or.inr (Or.inl ⟨rfl, h1, h2⟩)⟩
    · simp [P] at hv
    · simp [P] at hv
      obtain ⟨m, h1, h2, hm, rfl⟩ := (listSlice_mem_tail_dropLast_iff hndL (by omega) (by omega) v).mp hv
      exact ⟨m, hm, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩))⟩
  refine ⟨φ, P, ?_, ?_, ?_⟩
  · intro e
    rcases e with ⟨⟨a, b⟩, hlt, _⟩
    fin_cases a <;> fin_cases b <;> simp at hlt
    · refine ⟨listSlice_isChain hchL 0 i, listSlice_nodup hndL 0 i,
        listSlice_head? L (by omega) (by omega), listSlice_getLast? L (by omega) (by omega)⟩
    · refine ⟨by simp [P, List.isChain_cons_cons, h0k],
        by simp [P]; intro h; have := hL_inj 0 k (by omega) hk h; omega,
        by dsimp [P, φ, idx4]; rfl, by dsimp [P, φ, idx4]; rfl⟩
    · refine ⟨hp03_ch, hp03_nd, by dsimp [P, p03, φ, idx4]; rfl, by dsimp [P, φ, idx4]; exact hp03_last⟩
    · refine ⟨listSlice_isChain hchL i k, listSlice_nodup hndL i k,
        listSlice_head? L (by omega) (by omega), listSlice_getLast? L (by omega) (by omega)⟩
    · refine ⟨by simp [P, List.isChain_cons_cons, hab],
        by simp [P]; intro h; have := hL_inj i j hi hj h; omega,
        by dsimp [P, φ, idx4]; rfl, by dsimp [P, φ, idx4]; rfl⟩
    · refine ⟨listSlice_isChain hchL k j, listSlice_nodup hndL k j,
        listSlice_head? L (by omega) (by omega), listSlice_getLast? L (by omega) (by omega)⟩
  · intro e v hv
    obtain ⟨m, hm, rfl, hcases⟩ := hmid_idx e v hv
    rintro ⟨t, ht⟩
    have hmt : idx4 t = m := hL_inj _ _ (hidx4_lt t) hm ht
    fin_cases t <;> dsimp [idx4] at hmt <;> rcases hcases with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega
  · intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [List.mem_toFinset] at hv₁ hv₂
    obtain ⟨m₁, hm₁, rfl, hc₁⟩ := hmid_idx e₁ v hv₁
    obtain ⟨m₂, hm₂, hEq, hc₂⟩ := hmid_idx e₂ (L[m₁]'hm₁) hv₂
    have hm_eq : m₂ = m₁ := hL_inj m₂ m₁ hm₂ hm₁ hEq
    subst hm_eq
    rcases hc₁ with ⟨he1, h1a, h1b⟩ | ⟨he1, h1a, h1b⟩ | ⟨he1, h1a, h1b⟩ | ⟨he1, h1a, h1b⟩ <;>
    rcases hc₂ with ⟨he2, h2a, h2b⟩ | ⟨he2, h2a, h2b⟩ | ⟨he2, h2a, h2b⟩ | ⟨he2, h2a, h2b⟩ <;>
    first | exact hne (Subtype.ext (he1.trans he2.symm)) | omega

lemma exists_K4_subdiv_nonham {n : ℕ} {G : SimpleGraph (Fin n)}
    (hNo2 : NoTwoDisjointCycles G)
    (hAvoid : ∀ S : Finset (Fin n), S.card ≤ 2 → HasCycleAvoid G S)
    (hmin : ∀ v : Fin n, 3 ≤ (G.neighborFinset v).card)
    (L : List (Fin n)) (hlenL : 3 ≤ L.length) (hndL : L.Nodup) (hchL : L.IsChain G.Adj)
    (hwrap : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)))
    (hL_lt : L.length < n) :
    IsSubdiv K4 G := by
  have hL_inj : ∀ i j (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj → i = j := by
    intro i j hi hj hEq
    exact congr_arg Fin.val ((List.nodup_iff_injective_getElem.mp hndL) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hEq)
  have hL_card : L.toFinset.card = L.length := List.toFinset_card_of_nodup hndL
  let U : Finset (Fin n) := Finset.univ \ L.toFinset
  have hUne : U.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hL_card]
    omega
  obtain ⟨r, hrU⟩ := hUne
  let T : Finset (Fin n) := compIn G U r hrU
  let Att : Finset (Fin n) := L.toFinset.filter fun v => ∃ t ∈ T, G.Adj t v
  have hAtt_ge3 : 3 ≤ Att.card := by
    by_contra hlt; push Not at hlt
    have hAtt_le2 : Att.card ≤ 2 := by omega
    let B : Finset (Fin n) := Finset.univ \ (Att ∪ T)
    have hT_ne : T.Nonempty := ⟨r, mem_compIn_self hrU⟩
    have hT_disj_L : Disjoint T L.toFinset := by
      rw [Finset.disjoint_left]
      intro x hxT hxL
      exact (Finset.mem_sdiff.mp (compIn_subset hrU hxT)).2 hxL
    have hT_disj_Att : Disjoint T Att :=
      Disjoint.mono_right (Finset.filter_subset _ _) hT_disj_L
    have hB_ne : B.Nonempty := by
      have hsubA : Att ⊆ L.toFinset := Finset.filter_subset _ _
      have hLdiff_pos : 0 < (L.toFinset \ Att).card := by
        rw [Finset.card_sdiff_of_subset hsubA, hL_card]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hLdiff_pos
      rw [Finset.mem_sdiff] at hx
      refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩⟩
      rw [Finset.mem_union]; rintro (h | h)
      · exact hx.2 h
      · exact Finset.disjoint_left.mp hT_disj_L h hx.1
    have hTB_disj : Disjoint T B := by
      rw [Finset.disjoint_left]; intro x hxT hxB
      exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_union_right _ hxT)
    have hTB_eq : T ∪ B = Finset.univ \ Att := by
      ext x
      simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
      constructor
      · rintro (hxT | ⟨hxA, _⟩)
        · exact fun hxA => Finset.disjoint_left.mp hT_disj_Att hxT hxA
        · exact hxA
      · intro hxA
        by_cases hxT : x ∈ T
        · exact Or.inl hxT
        · exact Or.inr ⟨hxA, hxT⟩
    obtain ⟨t, htT, w, hwB, htw⟩ := connected_after_del_le_two hNo2 hAvoid hmin Att T B
      hAtt_le2 hT_ne hB_ne hTB_disj hTB_eq
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hwB
    by_cases hwL : w ∈ L.toFinset
    · exact hwB.2.1 (Finset.mem_filter.mpr ⟨hwL, t, htT, htw⟩)
    · have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwL⟩
      exact hwB.2.2 (compIn_closed hrU htT hwU htw)
  -- Pick 3 distinct vertices in Att, ordered by their indices i0 < i1 < i2 in L!
  have hex3 : ∃ i0 i1 i2 : ℕ, ∃ (h01 : i0 < i1) (h12 : i1 < i2) (h2 : i2 < L.length),
      L[i0]'(by omega) ∈ Att ∧ L[i1]'(by omega) ∈ Att ∧ L[i2]'h2 ∈ Att := by
    obtain ⟨x, hx, hcard1⟩ : ∃ x ∈ Att, (Att.erase x).card ≥ 2 := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Att.card)
      exact ⟨x, hx, by rw [Finset.card_erase_of_mem hx]; omega⟩
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (Att.erase x).card)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hy]; omega : 0 < ((Att.erase x).erase y).card)
    have hyA : y ∈ Att := Finset.mem_of_mem_erase hy
    have hzA : z ∈ Att := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    have hxz : x ≠ z := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)).symm
    have hyz : y ≠ z := (Finset.ne_of_mem_erase hz).symm
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_filter.mp hyA).1)
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_filter.mp hzA).1)
    have hab : a ≠ b := fun h => hxy (by congr 1)
    have hac : a ≠ c := fun h => hxz (by congr 1)
    have hbc : b ≠ c := fun h => hyz (by congr 1)
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
    · exact ⟨a, b, c, h1, h3, hc, hx, hyA, hzA⟩
    · exact ⟨a, c, b, h2, h3, hb, hx, hzA, hyA⟩
    · omega
    · exact ⟨c, a, b, h2, h1, hb, hzA, hx, hyA⟩
    · exact ⟨b, a, c, h1, h2, hc, hyA, hx, hzA⟩
    · omega
    · exact ⟨b, c, a, h3, h2, ha, hyA, hzA, hx⟩
    · exact ⟨c, b, a, h3, h1, ha, hzA, hyA, hx⟩
  obtain ⟨i0, i1, i2, h01, h12, hi2, hA0, hA1, hA2⟩ := hex3
  obtain ⟨_, t0, ht0T, ht0a⟩ := Finset.mem_filter.mp hA0
  obtain ⟨_, t1, ht1T, ht1a⟩ := Finset.mem_filter.mp hA1
  obtain ⟨_, t2, ht2T, ht2a⟩ := Finset.mem_filter.mp hA2
  -- Build 3 internally disjoint paths in T from a branch vertex x ∈ T to t0, t1, t2!
  obtain ⟨p01, hp01_nd, hp01_ch, hp01_T, hp01_h, hp01_l⟩ := compIn_path hrU ht0T ht1T
  obtain ⟨p20, hp20_nd, hp20_ch, hp20_T, hp20_h, hp20_l⟩ := compIn_path hrU ht2T ht0T
  have hhit : ∃ z ∈ p20, z ∈ p01.toFinset :=
    ⟨t0, List.mem_of_getLast? hp20_l, List.mem_toFinset.mpr (List.mem_of_head? hp01_h)⟩
  obtain ⟨q2, x, hq2_nd, hq2_ch, hq2_sub, hq2_h, hq2_l, hx_p01_f, hq2_disj⟩ :=
    hit_first_in_target p20 t2 p01.toFinset hp20_nd hp20_ch hp20_h hhit
  have hx_p01 : x ∈ p01 := List.mem_toFinset.mp hx_p01_f
  obtain ⟨ix, hix, hix_eq⟩ := List.getElem_of_mem hx_p01
  have hT_disj_L : ∀ w ∈ T, w ∉ L := fun w hwT hwL =>
    (Finset.mem_sdiff.mp (compIn_subset hrU hwT)).2 (List.mem_toFinset.mpr hwL)
  have hp01_in_T : ∀ w ∈ p01, w ∈ T := hp01_T
  have hq2_in_T : ∀ w ∈ q2, w ∈ T := fun w hw => hp20_T w (hq2_sub w hw)
  have hxT : x ∈ T := hp01_in_T x hx_p01
  -- The 3 tree paths from a0, a1, a2 to x (note K4 edges are (0,3), (1,3), (2,3) with φ 3 = x):
  -- P(0, 3): L[i0] :: listSlice p01 0 ix
  -- P(1, 3): L[i1] :: (listSlice p01 ix (p01.length - 1)).reverse
  -- P(2, 3): L[i2] :: q2
  let r0 : List (Fin n) := listSlice p01 0 ix
  let r1 : List (Fin n) := (listSlice p01 ix (p01.length - 1)).reverse
  let r2 : List (Fin n) := q2
  have hr0_h : r0.head? = some t0 := by
    rw [listSlice_head? p01 (Nat.zero_le ix) hix]
    have : p01.head? = some (p01[0]'(by omega)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rw [← this, hp01_h]
  have hr0_l : r0.getLast? = some x := by
    rw [listSlice_getLast? p01 (Nat.zero_le ix) hix, hix_eq]
  have hr1_h : r1.head? = some t1 := by
    rw [head?_reverse_eq_getLast?, listSlice_getLast? p01 (by omega) (by omega)]
    have hne01 : p01 ≠ [] := by intro h; rw [h] at hix; simp at hix
    have : p01.getLast? = some (p01[p01.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hne01, List.getLast_eq_getElem]
    rw [← this, hp01_l]
  have hr1_l : r1.getLast? = some x := by
    rw [getLast?_reverse_eq_head?, listSlice_head? p01 (by omega) (by omega), hix_eq]
  have hr0_T : ∀ w ∈ r0, w ∈ T := fun w hw => by
    obtain ⟨m, _, _, hm, rfl⟩ := (listSlice_mem_iff p01 (Nat.zero_le ix) hix w).mp hw
    exact hp01_in_T _ (List.getElem_mem hm)
  have hr1_T : ∀ w ∈ r1, w ∈ T := fun w hw => by
    rw [List.mem_reverse] at hw
    obtain ⟨m, _, _, hm, rfl⟩ := (listSlice_mem_iff p01 (by omega) (by omega) w).mp hw
    exact hp01_in_T _ (List.getElem_mem hm)
  -- Cycle arc (0, 2) going backwards around L: L[i0] -> ... -> L[0] -> L[len-1] -> ... -> L[i2]
  let arc20 : List (Fin n) := (listSlice L 0 i0).reverse ++ (listSlice L i2 (L.length - 1)).reverse
  have harc20_ch : arc20.IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨chain_reverse (fun h => h.symm) (listSlice_isChain hchL 0 i0),
      chain_reverse (fun h => h.symm) (listSlice_isChain hchL i2 (L.length - 1)), fun p hp q hq => ?_⟩
    have hp0 : (listSlice L 0 i0).reverse.getLast? = some (L[0]'(by omega)) := by
      rw [getLast?_reverse_eq_head?, listSlice_head? L (Nat.zero_le i0) (by omega)]
    have hql : (listSlice L i2 (L.length - 1)).reverse.head? = some (L[L.length - 1]'(by omega)) := by
      rw [head?_reverse_eq_getLast?, listSlice_getLast? L (by omega) (by omega)]
    rw [hp0] at hp; simp at hp; subst hp
    rw [hql] at hq; simp at hq; subst hq
    exact hwrap.symm
  have harc20_nd : arc20.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr (listSlice_nodup hndL 0 i0),
      List.nodup_reverse.mpr (listSlice_nodup hndL i2 (L.length - 1)), fun p hp q hq hEq => ?_⟩
    subst hEq
    rw [List.mem_reverse, listSlice_mem_iff L (Nat.zero_le i0) (by omega)] at hp
    rw [List.mem_reverse, listSlice_mem_iff L (by omega) (by omega)] at hq
    rcases hp with ⟨m1, _, h1, hm1, rfl⟩
    rcases hq with ⟨m2, h2, _, hm2, hEq'⟩
    have := hL_inj m2 m1 hm2 hm1 hEq'; omega
  have harc20_h : arc20.head? = some (L[i0]'(by omega)) := by
    have hne1 : (listSlice L 0 i0).reverse ≠ [] := by
      intro h; have := listSlice_length L (Nat.zero_le i0) (by omega)
      have h1 : (listSlice L 0 i0).length = 0 := by simpa using congr_arg List.length h
      omega
    dsimp only [arc20]
    rw [List.head?_append_of_ne_nil _ hne1, head?_reverse_eq_getLast?, listSlice_getLast? L (Nat.zero_le i0) (by omega)]
  have harc20_l : arc20.getLast? = some (L[i2]'hi2) := by
    have hne2 : (listSlice L i2 (L.length - 1)).reverse ≠ [] := by
      intro h; have := listSlice_length L (by omega : i2 ≤ L.length - 1) (by omega)
      have h1 : (listSlice L i2 (L.length - 1)).length = 0 := by simpa using congr_arg List.length h
      omega
    rw [List.getLast?_append_of_ne_nil _ hne2, getLast?_reverse_eq_head?, listSlice_head? L (by omega) (by omega)]
  have harc20_mid : ∀ v ∈ arc20.tail.dropLast,
      ∃ m, ∃ hm : m < L.length, L[m]'hm = v ∧ (m < i0 ∨ i2 < m) := by
    intro v hv
    have hmem := mem_of_mem_tail_dropLast hv
    have hne_end : v ≠ L[i0]'(by omega) ∧ v ≠ L[i2]'hi2 := by
      constructor
      · intro hEq; subst hEq
        cases ha : arc20 with
        | nil => rw [ha] at harc20_h; simp at harc20_h
        | cons z rest =>
          rw [ha] at harc20_h harc20_nd hv
          simp only [List.head?_cons, Option.some.injEq] at harc20_h
          rw [List.nodup_cons] at harc20_nd; simp only [List.tail_cons] at hv
          exact harc20_nd.1 (harc20_h ▸ List.mem_of_mem_dropLast hv)
      · intro hEq; subst hEq
        have hne_a : arc20 ≠ [] := by intro h; rw [h] at harc20_h; simp at harc20_h
        have hlast_a : arc20.getLast hne_a = L[i2]'hi2 := by
          rw [List.getLast?_eq_some_getLast hne_a] at harc20_l; exact Option.some.inj harc20_l
        have hsp := List.dropLast_append_getLast hne_a
        rw [hlast_a] at hsp
        rw [← hsp, List.nodup_append] at harc20_nd
        have hdl : L[i2]'hi2 ∈ arc20.dropLast := by
          cases ha : arc20 with
          | nil => exact absurd ha hne_a
          | cons z rest =>
            rw [ha] at hv
            cases rest with
            | nil => simp at hv
            | cons w rest' =>
              simp only [List.tail_cons] at hv
              simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil w rest'), hv]
        exact harc20_nd.2.2 _ hdl _ (List.mem_singleton_self _) rfl
    rw [List.mem_append, List.mem_reverse, List.mem_reverse] at hmem
    rcases hmem with h1 | h2
    · obtain ⟨m, _, hm_hi, hm, rfl⟩ := (listSlice_mem_iff L (Nat.zero_le i0) (by omega) v).mp h1
      have hne0 : m ≠ i0 := fun h => hne_end.1 (by congr 1)
      exact ⟨m, hm, rfl, Or.inl (by omega)⟩
    · obtain ⟨m, hm_lo, _, hm, rfl⟩ := (listSlice_mem_iff L (by omega) (by omega) v).mp h2
      have hne2 : m ≠ i2 := fun h => hne_end.2 (by congr 1)
      exact ⟨m, hm, rfl, Or.inr (by omega)⟩
  let φ : Fin 4 ↪ Fin n :=
    ⟨![L[i0]'(by omega), L[i1]'(by omega), L[i2]'hi2, x], by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp at h ⊢
      · exact absurd (hL_inj i0 i1 (by omega) (by omega) h) (by omega)
      · exact absurd (hL_inj i0 i2 (by omega) hi2 h) (by omega)
      · exact absurd (List.getElem_mem (by omega : i0 < L.length)) (h ▸ hT_disj_L x hxT)
      · exact absurd (hL_inj i1 i0 (by omega) (by omega) h) (by omega)
      · exact absurd (hL_inj i1 i2 (by omega) hi2 h) (by omega)
      · exact absurd (List.getElem_mem (by omega : i1 < L.length)) (h ▸ hT_disj_L x hxT)
      · exact absurd (hL_inj i2 i0 hi2 (by omega) h) (by omega)
      · exact absurd (hL_inj i2 i1 hi2 (by omega) h) (by omega)
      · exact absurd (List.getElem_mem hi2) (h ▸ hT_disj_L x hxT)
      · exact absurd (List.getElem_mem (by omega : i0 < L.length)) (h.symm ▸ hT_disj_L x hxT)
      · exact absurd (List.getElem_mem (by omega : i1 < L.length)) (h.symm ▸ hT_disj_L x hxT)
      · exact absurd (List.getElem_mem hi2) (h.symm ▸ hT_disj_L x hxT)⟩
  let P : Edge K4 → List (Fin n) := fun e =>
    if e.val = (0, 1) then listSlice L i0 i1
    else if e.val = (1, 2) then listSlice L i1 i2
    else if e.val = (0, 2) then arc20
    else if e.val = (0, 3) then (L[i0]'(by omega)) :: r0
    else if e.val = (1, 3) then (L[i1]'(by omega)) :: r1
    else (L[i2]'hi2) :: r2
  have hcons_props : ∀ (a t : Fin n) (r : List (Fin n)),
      a ∈ L → G.Adj t a → r.Nodup → r.IsChain G.Adj → (∀ w ∈ r, w ∈ T) →
      r.head? = some t → r.getLast? = some x →
      (a :: r).IsChain G.Adj ∧ (a :: r).Nodup ∧
      (a :: r).head? = some a ∧ (a :: r).getLast? = some x := by
    intro a t r haL hta hr_nd hr_ch hr_T hr_h hr_l
    have hr_ne : r ≠ [] := by intro h; rw [h] at hr_h; simp at hr_h
    refine ⟨?_, List.nodup_cons.mpr ⟨fun h => hT_disj_L a (hr_T a h) haL, hr_nd⟩, rfl, ?_⟩
    · cases hr_eq : r with
      | nil => exact absurd hr_eq hr_ne
      | cons z rest =>
        rw [hr_eq] at hr_h hr_ch
        simp only [List.head?_cons, Option.some.injEq] at hr_h; subst z
        exact List.isChain_cons_cons.mpr ⟨hta.symm, hr_ch⟩
    · rw [List.getLast?_cons_of_ne_nil hr_ne, hr_l]
  -- Helper: interior of (a :: r) is r.dropLast, so every element is in T, in r, and ≠ x!
  have hcons_mid : ∀ (a : Fin n) (r : List (Fin n)),
      r.Nodup → r.getLast? = some x →
      ∀ v ∈ (a :: r).tail.dropLast, v ∈ r.dropLast ∧ v ∈ r ∧ v ≠ x := by
    intro a r hr_nd hr_l v hv
    simp only [List.tail_cons] at hv
    have hne_r : r ≠ [] := by intro h; rw [h] at hr_l; simp at hr_l
    have hlast_r : r.getLast hne_r = x := by
      rw [List.getLast?_eq_some_getLast hne_r] at hr_l; exact Option.some.inj hr_l
    have hsp := List.dropLast_append_getLast hne_r
    rw [hlast_r] at hsp
    rw [← hsp, List.nodup_append] at hr_nd
    exact ⟨hv, List.mem_of_mem_dropLast hv, fun hEq => hr_nd.2.2 _ hv _ (List.mem_singleton_self _) hEq⟩
  -- Disjointness between r0.dropLast, r1.dropLast, and r2.dropLast:
  have hr0_idx : ∀ v ∈ r0.dropLast, ∃ m, m < ix ∧ ∃ hm : m < p01.length, p01[m]'hm = v := by
    intro v hv
    have hne : r0 ≠ [] := by intro h; rw [h] at hr0_l; simp at hr0_l
    have hlast_r : r0.getLast hne = x := by rw [List.getLast?_eq_some_getLast hne] at hr0_l; exact Option.some.inj hr0_l
    have hnd_r : r0.Nodup := listSlice_nodup hp01_nd 0 ix
    have hsp := List.dropLast_append_getLast hne; rw [hlast_r] at hsp
    rw [← hsp, List.nodup_append] at hnd_r
    have hne_x : v ≠ x := fun h => hnd_r.2.2 _ hv _ (List.mem_singleton_self _) h
    obtain ⟨m, _, hm_le, hm, rfl⟩ := (listSlice_mem_iff p01 (Nat.zero_le ix) hix v).mp (List.mem_of_mem_dropLast hv)
    have hne_ix : m ≠ ix := fun h => hne_x (by subst h; exact hix_eq)
    exact ⟨m, by omega, hm, rfl⟩
  have hr1_idx : ∀ v ∈ r1.dropLast, ∃ m, ix < m ∧ ∃ hm : m < p01.length, p01[m]'hm = v := by
    intro v hv
    have hne : r1 ≠ [] := by intro h; rw [h] at hr1_l; simp at hr1_l
    have hlast_r : r1.getLast hne = x := by rw [List.getLast?_eq_some_getLast hne] at hr1_l; exact Option.some.inj hr1_l
    have hnd_r : r1.Nodup := List.nodup_reverse.mpr (listSlice_nodup hp01_nd ix (p01.length - 1))
    have hsp := List.dropLast_append_getLast hne; rw [hlast_r] at hsp
    rw [← hsp, List.nodup_append] at hnd_r
    have hne_x : v ≠ x := fun h => hnd_r.2.2 _ hv _ (List.mem_singleton_self _) h
    have hv' : v ∈ listSlice p01 ix (p01.length - 1) := List.mem_reverse.mp (List.mem_of_mem_dropLast hv)
    obtain ⟨m, hm_lo, _, hm, rfl⟩ := (listSlice_mem_iff p01 (by omega) (by omega) v).mp hv'
    have hne_ix : m ≠ ix := fun h => hne_x (by subst h; exact hix_eq)
    exact ⟨m, by omega, hm, rfl⟩
  have hp01_inj : ∀ a b (ha : a < p01.length) (hb : b < p01.length), p01[a]'ha = p01[b]'hb → a = b :=
    fun a b ha hb h => congr_arg Fin.val ((List.nodup_iff_injective_getElem.mp hp01_nd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hphi_vals : φ 0 = L[i0]'(by omega) ∧ φ 1 = L[i1]'(by omega) ∧ φ 2 = L[i2]'hi2 ∧ φ 3 = x :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hmem_range_phi : ∀ w ∈ Set.range φ,
      w = L[i0]'(by omega) ∨ w = L[i1]'(by omega) ∨ w = L[i2]'hi2 ∨ w = x := by
    rintro w ⟨t, rfl⟩
    fin_cases t
    · exact Or.inl hphi_vals.1
    · exact Or.inr (Or.inl hphi_vals.2.1)
    · exact Or.inr (Or.inr (Or.inl hphi_vals.2.2.1))
    · exact Or.inr (Or.inr (Or.inr hphi_vals.2.2.2))
  have hbucket : ∀ (e : Edge K4) (v : Fin n), v ∈ (P e).tail.dropLast →
      (e.val = (0, 1) ∧ ∃ m, i0 < m ∧ m < i1 ∧ ∃ hm : m < L.length, L[m]'hm = v) ∨
      (e.val = (1, 2) ∧ ∃ m, i1 < m ∧ m < i2 ∧ ∃ hm : m < L.length, L[m]'hm = v) ∨
      (e.val = (0, 2) ∧ ∃ m, (m < i0 ∨ i2 < m) ∧ ∃ hm : m < L.length, L[m]'hm = v) ∨
      (e.val = (0, 3) ∧ ∃ m, m < ix ∧ ∃ hm : m < p01.length, p01[m]'hm = v) ∨
      (e.val = (1, 3) ∧ ∃ m, ix < m ∧ ∃ hm : m < p01.length, p01[m]'hm = v) ∨
      (e.val = (2, 3) ∧ v ∈ q2.dropLast) := by
    intro e v hv
    rcases e with ⟨⟨a, b⟩, hlt, _⟩
    fin_cases a <;> fin_cases b <;> simp at hlt
    · change v ∈ (listSlice L i0 i1).tail.dropLast at hv
      obtain ⟨m, h1, h2, hm, rfl⟩ := (listSlice_mem_tail_dropLast_iff hndL (by omega) (by omega) v).mp hv
      exact Or.inl ⟨rfl, m, h1, h2, hm, rfl⟩
    · change v ∈ arc20.tail.dropLast at hv
      obtain ⟨m, hm, rfl, h12⟩ := harc20_mid v hv
      exact Or.inr (Or.inr (Or.inl ⟨rfl, m, h12, hm, rfl⟩))
    · change v ∈ r0.dropLast at hv
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hr0_idx v hv⟩)))
    · change v ∈ (listSlice L i1 i2).tail.dropLast at hv
      obtain ⟨m, h1, h2, hm, rfl⟩ := (listSlice_mem_tail_dropLast_iff hndL (by omega) (by omega) v).mp hv
      exact Or.inr (Or.inl ⟨rfl, m, h1, h2, hm, rfl⟩)
    · change v ∈ r1.dropLast at hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hr1_idx v hv⟩))))
    · change v ∈ q2.dropLast at hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hv⟩))))
  have hnot_L_T : ∀ {m₁ m₂} (hm₁ : m₁ < L.length) (hm₂ : m₂ < p01.length),
      L[m₁]'hm₁ = p01[m₂]'hm₂ → False := fun hm₁ hm₂ hEq =>
    hT_disj_L _ (hp01_in_T _ (List.getElem_mem hm₂)) (hEq ▸ List.getElem_mem hm₁)
  have hnot_L_q2 : ∀ {m₁} (hm₁ : m₁ < L.length), L[m₁]'hm₁ ∈ q2.dropLast → False :=
    fun hm₁ hq => hT_disj_L _ (hq2_in_T _ (List.mem_of_mem_dropLast hq)) (List.getElem_mem hm₁)
  have hnot_p01_q2 : ∀ {m₁} (hm₁ : m₁ < p01.length), p01[m₁]'hm₁ ∈ q2.dropLast → False :=
    fun hm₁ hq => hq2_disj _ hq (List.mem_toFinset.mpr (List.getElem_mem hm₁))
  have hbucket_id : ∀ (e : Edge K4) (v : Fin n), v ∈ (P e).tail.dropLast →
      (∃ m, i0 < m ∧ m < i1 ∧ ∃ hm : m < L.length, L[m]'hm = v) ∧ e.val = (0, 1) ∨
      (∃ m, i1 < m ∧ m < i2 ∧ ∃ hm : m < L.length, L[m]'hm = v) ∧ e.val = (1, 2) ∨
      (∃ m, (m < i0 ∨ i2 < m) ∧ ∃ hm : m < L.length, L[m]'hm = v) ∧ e.val = (0, 2) ∨
      (∃ m, m < ix ∧ ∃ hm : m < p01.length, p01[m]'hm = v) ∧ e.val = (0, 3) ∨
      (∃ m, ix < m ∧ ∃ hm : m < p01.length, p01[m]'hm = v) ∧ e.val = (1, 3) ∨
      (v ∈ q2.dropLast) ∧ e.val = (2, 3) := by
    intro e v hv
    rcases hbucket e v hv with ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩
    · exact Or.inl ⟨h, he⟩
    · exact Or.inr (Or.inl ⟨h, he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, he⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, he⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, he⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, he⟩))))
  -- Assign each interior vertex a deterministic tag in Fin 6:
  let tag : Fin n → Fin 6 := fun v =>
    if ∃ m, i0 < m ∧ m < i1 ∧ ∃ hm : m < L.length, L[m]'hm = v then 0
    else if ∃ m, i1 < m ∧ m < i2 ∧ ∃ hm : m < L.length, L[m]'hm = v then 1
    else if ∃ m, (m < i0 ∨ i2 < m) ∧ ∃ hm : m < L.length, L[m]'hm = v then 2
    else if ∃ m, m < ix ∧ ∃ hm : m < p01.length, p01[m]'hm = v then 3
    else if ∃ m, ix < m ∧ ∃ hm : m < p01.length, p01[m]'hm = v then 4
    else 5
  have htag_eq : ∀ (e : Edge K4) (v : Fin n), v ∈ (P e).tail.dropLast →
      (tag v = 0 ∧ e.val = (0, 1)) ∨ (tag v = 1 ∧ e.val = (1, 2)) ∨
      (tag v = 2 ∧ e.val = (0, 2)) ∨ (tag v = 3 ∧ e.val = (0, 3)) ∨
      (tag v = 4 ∧ e.val = (1, 3)) ∨ (tag v = 5 ∧ e.val = (2, 3)) := by
    intro e v hv
    rcases hbucket_id e v hv with ⟨h0, he⟩ | ⟨h1, he⟩ | ⟨h2, he⟩ | ⟨h3, he⟩ | ⟨h4, he⟩ | ⟨h5, he⟩
    · left; exact ⟨by simp [tag, h0], he⟩
    · right; left
      have hn0 : ¬ ∃ m, i0 < m ∧ m < i1 ∧ ∃ hm : m < L.length, L[m]'hm = v := by
        rintro ⟨m₁, _, h1b, hm₁, hEq₁⟩; rcases h1 with ⟨m₂, h2a, _, hm₂, hEq₂⟩
        have := hL_inj m₁ m₂ hm₁ hm₂ (hEq₁.trans hEq₂.symm); omega
      exact ⟨by simp [tag, hn0, h1], he⟩
    · right; right; left
      have hn0 : ¬ ∃ m, i0 < m ∧ m < i1 ∧ ∃ hm : m < L.length, L[m]'hm = v := by
        rintro ⟨m₁, h1a, h1b, hm₁, hEq₁⟩; rcases h2 with ⟨m₂, h2ab, hm₂, hEq₂⟩
        have := hL_inj m₁ m₂ hm₁ hm₂ (hEq₁.trans hEq₂.symm); omega
      have hn1 : ¬ ∃ m, i1 < m ∧ m < i2 ∧ ∃ hm : m < L.length, L[m]'hm = v := by
        rintro ⟨m₁, h1a, h1b, hm₁, hEq₁⟩; rcases h2 with ⟨m₂, h2ab, hm₂, hEq₂⟩
        have := hL_inj m₁ m₂ hm₁ hm₂ (hEq₁.trans hEq₂.symm); omega
      exact ⟨by simp [tag, hn0, hn1, h2], he⟩
    · right; right; right; left
      have ⟨m₃, hm₃_lt, hm₃, hEq₃⟩ := h3
      have hnL : ∀ m (hm : m < L.length), L[m]'hm ≠ v := fun m hm hEq =>
        hnot_L_T hm hm₃ (hEq.trans hEq₃.symm)
      have hn0 : ¬ ∃ m, i0 < m ∧ m < i1 ∧ ∃ hm : m < L.length, L[m]'hm = v := by
        rintro ⟨m, _, _, hm, hEq⟩; exact hnL m hm hEq
      have hn1 : ¬ ∃ m, i1 < m ∧ m < i2 ∧ ∃ hm : m < L.length, L[m]'hm = v := by
        rintro ⟨m, _, _, hm, hEq⟩; exact hnL m hm hEq
      have hn2 : ¬ ∃ m, (m < i0 ∨ i2 < m) ∧ ∃ hm : m < L.length, L[m]'hm = v := by
        rintro ⟨m, _, hm, hEq⟩; exact hnL m hm hEq
      exact ⟨by simp [tag, hn0, hn1, hn2, h3], he⟩
    · right; right; right; right; left
      have ⟨m₄, hm₄_gt, hm₄, hEq₄⟩ := h4
      have hnL : ∀ m (hm : m < L.length), L[m]'hm ≠ v := fun m hm hEq =>
        hnot_L_T hm hm₄ (hEq.trans hEq₄.symm)
      have hn0 : ¬ ∃ m, i0 < m ∧ m < i1 ∧ ∃ hm : m < L.length, L[m]'hm = v := by
        rintro ⟨m, _, _, hm, hEq⟩; exact hnL m hm hEq
      have hn1 : ¬ ∃ m, i1 < m ∧ m < i2 ∧ ∃ hm : m < L.length, L[m]'hm = v := by
        rintro ⟨m, _, _, hm, hEq⟩; exact hnL m hm hEq
      have hn2 : ¬ ∃ m, (m < i0 ∨ i2 < m) ∧ ∃ hm : m < L.length, L[m]'hm = v := by
        rintro ⟨m, _, hm, hEq⟩; exact hnL m hm hEq
      have hn3 : ¬ ∃ m, m < ix ∧ ∃ hm : m < p01.length, p01[m]'hm = v := by
        rintro ⟨m₃, hm₃_lt, hm₃, hEq₃⟩
        have := hp01_inj m₃ m₄ hm₃ hm₄ (hEq₃.trans hEq₄.symm); omega
      exact ⟨by simp [tag, hn0, hn1, hn2, hn3, h4], he⟩
    · right; right; right; right; right
      have hnL : ∀ m (hm : m < L.length), L[m]'hm ≠ v := fun m hm hEq =>
        hnot_L_q2 hm (hEq ▸ h5)
      have hnP : ∀ m (hm : m < p01.length), p01[m]'hm ≠ v := fun m hm hEq =>
        hnot_p01_q2 hm (hEq ▸ h5)
      have hn0 : ¬ ∃ m, i0 < m ∧ m < i1 ∧ ∃ hm : m < L.length, L[m]'hm = v := by
        rintro ⟨m, _, _, hm, hEq⟩; exact hnL m hm hEq
      have hn1 : ¬ ∃ m, i1 < m ∧ m < i2 ∧ ∃ hm : m < L.length, L[m]'hm = v := by
        rintro ⟨m, _, _, hm, hEq⟩; exact hnL m hm hEq
      have hn2 : ¬ ∃ m, (m < i0 ∨ i2 < m) ∧ ∃ hm : m < L.length, L[m]'hm = v := by
        rintro ⟨m, _, hm, hEq⟩; exact hnL m hm hEq
      have hn3 : ¬ ∃ m, m < ix ∧ ∃ hm : m < p01.length, p01[m]'hm = v := by
        rintro ⟨m, _, hm, hEq⟩; exact hnP m hm hEq
      have hn4 : ¬ ∃ m, ix < m ∧ ∃ hm : m < p01.length, p01[m]'hm = v := by
        rintro ⟨m, _, hm, hEq⟩; exact hnP m hm hEq
      exact ⟨by simp [tag, hn0, hn1, hn2, hn3, hn4], he⟩
  refine ⟨φ, P, ?_, ?_, ?_⟩
  · intro e
    rcases e with ⟨⟨a, b⟩, hlt, _⟩
    fin_cases a <;> fin_cases b <;> simp at hlt
    · refine ⟨listSlice_isChain hchL i0 i1, listSlice_nodup hndL i0 i1,
        listSlice_head? L (by omega) (by omega), listSlice_getLast? L (by omega) (by omega)⟩
    · exact ⟨harc20_ch, harc20_nd, harc20_h, harc20_l⟩
    · exact hcons_props _ t0 r0 (List.getElem_mem (by omega)) ht0a
        (listSlice_nodup hp01_nd 0 ix) (listSlice_isChain hp01_ch 0 ix) hr0_T hr0_h hr0_l
    · refine ⟨listSlice_isChain hchL i1 i2, listSlice_nodup hndL i1 i2,
        listSlice_head? L (by omega) (by omega), listSlice_getLast? L (by omega) (by omega)⟩
    · exact hcons_props _ t1 r1 (List.getElem_mem (by omega)) ht1a
        (List.nodup_reverse.mpr (listSlice_nodup hp01_nd ix (p01.length - 1)))
        (chain_reverse (fun h => h.symm) (listSlice_isChain hp01_ch ix (p01.length - 1)))
        hr1_T hr1_h hr1_l
    · exact hcons_props _ t2 r2 (List.getElem_mem hi2) ht2a hq2_nd hq2_ch hq2_in_T hq2_h hq2_l
  · intro e v hv hmem_r
    have hvb := hbucket e v hv
    rcases hmem_range_phi v hmem_r with hv0 | hv1 | hv2 | hvx
    · subst hv0
      rcases hvb with ⟨_, m, h1, h2, hm, hEq⟩ | ⟨_, m, h1, h2, hm, hEq⟩ |
          ⟨_, m, h12, hm, hEq⟩ | ⟨_, m, _, hm, hEq⟩ | ⟨_, m, _, hm, hEq⟩ | ⟨_, hq⟩
      · have := hL_inj m i0 hm (by omega) hEq; omega
      · have := hL_inj m i0 hm (by omega) hEq; omega
      · have := hL_inj m i0 hm (by omega) hEq; omega
      · exact hnot_L_T (by omega) hm hEq.symm
      · exact hnot_L_T (by omega) hm hEq.symm
      · exact hnot_L_q2 (by omega) hq
    · subst hv1
      rcases hvb with ⟨_, m, h1, h2, hm, hEq⟩ | ⟨_, m, h1, h2, hm, hEq⟩ |
          ⟨_, m, h12, hm, hEq⟩ | ⟨_, m, _, hm, hEq⟩ | ⟨_, m, _, hm, hEq⟩ | ⟨_, hq⟩
      · have := hL_inj m i1 hm (by omega) hEq; omega
      · have := hL_inj m i1 hm (by omega) hEq; omega
      · have := hL_inj m i1 hm (by omega) hEq; omega
      · exact hnot_L_T (by omega) hm hEq.symm
      · exact hnot_L_T (by omega) hm hEq.symm
      · exact hnot_L_q2 (by omega) hq
    · subst hv2
      rcases hvb with ⟨_, m, h1, h2, hm, hEq⟩ | ⟨_, m, h1, h2, hm, hEq⟩ |
          ⟨_, m, h12, hm, hEq⟩ | ⟨_, m, _, hm, hEq⟩ | ⟨_, m, _, hm, hEq⟩ | ⟨_, hq⟩
      · have := hL_inj m i2 hm hi2 hEq; omega
      · have := hL_inj m i2 hm hi2 hEq; omega
      · have := hL_inj m i2 hm hi2 hEq; omega
      · exact hnot_L_T hi2 hm hEq.symm
      · exact hnot_L_T hi2 hm hEq.symm
      · exact hnot_L_q2 hi2 hq
    · subst v
      rcases hvb with ⟨_, m, _, _, hm, hEq⟩ | ⟨_, m, _, _, hm, hEq⟩ |
          ⟨_, m, _, hm, hEq⟩ | ⟨_, m, hlt, hm, hEq⟩ | ⟨_, m, hgt, hm, hEq⟩ | ⟨_, hq⟩
      · exact hT_disj_L x hxT (hEq ▸ List.getElem_mem hm)
      · exact hT_disj_L x hxT (hEq ▸ List.getElem_mem hm)
      · exact hT_disj_L x hxT (hEq ▸ List.getElem_mem hm)
      · have := hp01_inj m ix hm hix (hEq.trans hix_eq.symm); omega
      · have := hp01_inj m ix hm hix (hEq.trans hix_eq.symm); omega
      · exact hq2_disj x hq hx_p01_f
  · intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [List.mem_toFinset] at hv₁ hv₂
    have ht₁ := htag_eq e₁ v hv₁
    have ht₂ := htag_eq e₂ v hv₂
    have hval_of_tag : ∀ e : Edge K4, ∀ w ∈ (P e).tail.dropLast,
        e.val = match tag w with
          | 0 => (0, 1) | 1 => (1, 2) | 2 => (0, 2) | 3 => (0, 3) | 4 => (1, 3) | 5 => (2, 3) := by
      intro e w hw
      rcases htag_eq e w hw with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ <;>
        simp [h, he]
    exact hne (Subtype.ext ((hval_of_tag e₁ v hv₁).trans (hval_of_tag e₂ v hv₂).symm))

/-- A `K₄`-subdivision in `G` exists whenever `6 ≤ n`, `cp < 2`, `cc ≥ 3`, and `δ ≥ 3`. -/
lemma exists_K4_subdiv {n : ℕ} {G : SimpleGraph (Fin n)} (hn6 : 6 ≤ n)
    (hNo2 : NoTwoDisjointCycles G)
    (hAvoid : ∀ S : Finset (Fin n), S.card ≤ 2 → HasCycleAvoid G S)
    (hmin : ∀ v : Fin n, 3 ≤ (G.neighborFinset v).card) :
    IsSubdiv K4 G := by
  obtain ⟨u₀, c₀, hc₀, _⟩ := hAvoid ∅ (by simp)
  obtain ⟨hlenL, hndL, hchL, hheadL, ⟨b₀, hlastL, hbu₀⟩, _⟩ := list_of_cycle hc₀
  set L := c₀.support.dropLast
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hL0 : L[0]'(by omega) = u₀ := by
    have : L.head? = some (L[0]'(by omega)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rw [hheadL] at this; exact Option.some.inj this.symm
  have hLlast : L[L.length - 1]'(by omega) = b₀ := by
    have : L.getLast? = some (L[L.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hneL, List.getLast_eq_getElem]
    rw [hlastL] at this; exact Option.some.inj this.symm
  have hwrap : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
    rw [hL0, hLlast]; exact hbu₀
  have hL_le : L.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hndL]
    calc L.toFinset.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Finset.card_fin n
  by_cases hHam : L.length = n
  · exact exists_K4_subdiv_ham hn6 hNo2 hAvoid hmin L hlenL hndL hchL hwrap hHam
  · exact exists_K4_subdiv_nonham hNo2 hAvoid hmin L hlenL hndL hchL hwrap (lt_of_le_of_ne hL_le hHam)

/-! ### Part 4D: `K4`-Subdivision Helpers, Forbidden Bridges, and Component Structure -/

structure K4Data {n : ℕ} (G : SimpleGraph (Fin n)) where
  φ : Fin 4 ↪ Fin n
  P : Edge K4 → List (Fin n)
  chain : ∀ e, (P e).IsChain G.Adj
  nodup : ∀ e, (P e).Nodup
  head : ∀ e, (P e).head? = some (φ e.val.1)
  last : ∀ e, (P e).getLast? = some (φ e.val.2)
  mid_branch : ∀ e, ∀ v ∈ (P e).tail.dropLast, v ∉ Set.range φ
  mid_disj : ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (P e₁).tail.dropLast.toFinset (P e₂).tail.dropLast.toFinset

def k4Edge (i j : Fin 4) (hij : i ≠ j) : Edge K4 :=
  if h : i < j then ⟨(i, j), h, hij⟩
  else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h) hij.symm, hij.symm⟩

lemma k4Edge_symm (i j : Fin 4) (hij : i ≠ j) : k4Edge j i hij.symm = k4Edge i j hij := by
  unfold k4Edge
  by_cases h : i < j
  · have h2 : ¬ j < i := not_lt_of_gt h; simp [h, h2]
  · have h2 : j < i := lt_of_le_of_ne (le_of_not_gt h) hij.symm; simp [h, h2]

lemma k4Edge_eq_iff {i j a b : Fin 4} (hij : i ≠ j) (hab : a ≠ b) :
    k4Edge i j hij = k4Edge a b hab ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  unfold k4Edge
  by_cases h1 : i < j <;> by_cases h2 : a < b <;>
    simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq]
  · constructor
    · exact Or.inl
    · rintro (h | ⟨rfl, rfl⟩)
      · exact h
      · exact absurd h2 (not_lt_of_gt h1)
  · have h2' : b < a := lt_of_le_of_ne (le_of_not_gt h2) hab.symm
    constructor
    · exact Or.inr
    · rintro (⟨rfl, rfl⟩ | h)
      · exact absurd h1 h2
      · exact h
  · have h1' : j < i := lt_of_le_of_ne (le_of_not_gt h1) hij.symm
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd h2 h1
      · exact ⟨rfl, rfl⟩
  · have h1' : j < i := lt_of_le_of_ne (le_of_not_gt h1) hij.symm
    have h2' : b < a := lt_of_le_of_ne (le_of_not_gt h2) hab.symm
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact absurd h2' (not_lt_of_gt h1')

lemma k4Edge_ne_of_not_mem {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d)
    (h : (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d)) : k4Edge a b hab ≠ k4Edge c d hcd := by
  rw [ne_eq, k4Edge_eq_iff]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact h3 h1
  · exact h4 h2
  · exact h4 h1
  · exact h3 h2

def K4Data.path {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j : Fin 4) (hij : i ≠ j) : List (Fin n) :=
  if h : i < j then H.P ⟨(i, j), h, hij⟩
  else (H.P ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h) hij.symm, hij.symm⟩).reverse

lemma K4Data.path_chain {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j : Fin 4) (hij : i ≠ j) : (H.path i j hij).IsChain G.Adj := by
  unfold K4Data.path; split_ifs
  · exact H.chain _
  · exact chain_reverse (fun h => h.symm) (H.chain _)

lemma K4Data.path_nodup {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j : Fin 4) (hij : i ≠ j) : (H.path i j hij).Nodup := by
  unfold K4Data.path; split_ifs
  · exact H.nodup _
  · exact List.nodup_reverse.mpr (H.nodup _)

lemma K4Data.path_head? {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j : Fin 4) (hij : i ≠ j) : (H.path i j hij).head? = some (H.φ i) := by
  unfold K4Data.path; split_ifs
  · exact H.head _
  · rw [head?_reverse_eq_getLast?]; exact H.last _

lemma K4Data.path_getLast? {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j : Fin 4) (hij : i ≠ j) : (H.path i j hij).getLast? = some (H.φ j) := by
  unfold K4Data.path; split_ifs
  · exact H.last _
  · rw [getLast?_reverse_eq_head?]; exact H.head _

lemma K4Data.path_reverse {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j : Fin 4) (hij : i ≠ j) : (H.path i j hij).reverse = H.path j i hij.symm := by
  unfold K4Data.path
  by_cases h : i < j
  · have h2 : ¬ j < i := not_lt_of_gt h; simp [h, h2]
  · have h2 : j < i := lt_of_le_of_ne (le_of_not_gt h) hij.symm; simp [h, h2]

def K4Data.int {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j : Fin 4) (hij : i ≠ j) : Finset (Fin n) :=
  (H.path i j hij).tail.dropLast.toFinset

lemma K4Data.int_eq_edge {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j : Fin 4) (hij : i ≠ j) :
    H.int i j hij = (H.P (k4Edge i j hij)).tail.dropLast.toFinset := by
  unfold K4Data.int K4Data.path k4Edge
  split_ifs
  · rfl
  · rw [tail_dropLast_reverse]
    ext v; simp

lemma K4Data.int_symm {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j : Fin 4) (hij : i ≠ j) : H.int j i hij.symm = H.int i j hij := by
  rw [H.int_eq_edge, H.int_eq_edge, k4Edge_symm]

lemma K4Data.int_disj_branch {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j : Fin 4) (hij : i ≠ j) {v : Fin n} (hv : v ∈ H.int i j hij) (k : Fin 4) :
    v ≠ H.φ k := by
  rw [H.int_eq_edge, List.mem_toFinset] at hv
  intro h; exact H.mid_branch (k4Edge i j hij) v hv ⟨k, h.symm⟩

lemma K4Data.int_disj {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {i j a b : Fin 4} (hij : i ≠ j) (hab : a ≠ b)
    (hne : k4Edge i j hij ≠ k4Edge a b hab) :
    Disjoint (H.int i j hij) (H.int a b hab) := by
  rw [H.int_eq_edge, H.int_eq_edge]
  exact H.mid_disj _ _ hne

lemma K4Data.mem_path_iff {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j : Fin 4) (hij : i ≠ j) (v : Fin n) :
    v ∈ H.path i j hij ↔ v = H.φ i ∨ v = H.φ j ∨ v ∈ H.int i j hij := by
  constructor
  · intro hv
    rcases mem_list_eq_head_or_last_or_mid (H.path_head? i j hij) (H.path_getLast? i j hij) hv
      with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (List.mem_toFinset.mpr h3))
  · rintro (rfl | rfl | hm)
    · exact List.mem_of_head? (H.path_head? i j hij)
    · exact List.mem_of_getLast? (H.path_getLast? i j hij)
    · exact mem_of_mem_tail_dropLast (List.mem_toFinset.mp hm)

noncomputable def K4Data.verts {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G) : Finset (Fin n) :=
  (Finset.univ.image H.φ) ∪ Finset.univ.biUnion fun e : Edge K4 => (H.P e).tail.dropLast.toFinset

lemma K4Data.branch_mem_verts {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G) (i : Fin 4) :
    H.φ i ∈ H.verts :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

lemma K4Data.int_subset_verts {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j : Fin 4) (hij : i ≠ j) : H.int i j hij ⊆ H.verts := by
  intro v hv
  rw [H.int_eq_edge] at hv
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k4Edge i j hij, Finset.mem_univ _, hv⟩)

lemma K4Data.mem_verts_cases {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G) {v : Fin n}
    (hv : v ∈ H.verts) :
    (∃ i : Fin 4, v = H.φ i) ∨ ∃ i j : Fin 4, ∃ hij : i ≠ j, v ∈ H.int i j hij := by
  rcases Finset.mem_union.mp hv with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    exact Or.inl ⟨i, rfl⟩
  · rcases Finset.mem_biUnion.mp h2 with ⟨e, _, he⟩
    refine Or.inr ⟨e.val.1, e.val.2, e.2.1.ne, ?_⟩
    rw [H.int_eq_edge]
    have hke : k4Edge e.val.1 e.val.2 e.2.1.ne = e := by
      unfold k4Edge; rw [dif_pos e.2.1]
    rw [hke]; exact he

/-- Concatenate two `G.Adj`-chains `p` (`a → b`) and `q` (`b → c`) sharing only `b`. -/
lemma path_concat {n : ℕ} {G : SimpleGraph (Fin n)} (p q : List (Fin n)) (a b c : Fin n)
    (hpc : p.IsChain G.Adj) (hpnd : p.Nodup) (hph : p.head? = some a) (hpl : p.getLast? = some b)
    (hqc : q.IsChain G.Adj) (hqnd : q.Nodup) (hqh : q.head? = some b) (hql : q.getLast? = some c)
    (hdisj : ∀ x ∈ p.dropLast, x ∉ q) :
    let r := p.dropLast ++ q
    r.IsChain G.Adj ∧ r.Nodup ∧ r.head? = some a ∧ r.getLast? = some c ∧
    (∀ x, x ∈ r ↔ x ∈ p ∨ x ∈ q) := by
  intro r
  have hp_ne : p ≠ [] := by intro h; rw [h] at hph; simp at hph
  have hq_ne : q ≠ [] := by intro h; rw [h] at hqh; simp at hqh
  have hplast : p.getLast hp_ne = b := by
    rw [List.getLast?_eq_some_getLast hp_ne] at hpl; exact Option.some.inj hpl
  have hpsplit : p.dropLast ++ [b] = p := by
    have := List.dropLast_append_getLast hp_ne; rwa [hplast] at this
  have hch_r : r.IsChain G.Adj := by
    rw [List.isChain_append]
    rw [← hpsplit, List.isChain_append] at hpc
    refine ⟨hpc.1, hqc, fun x hx y hy => ?_⟩
    rw [hqh] at hy; simp at hy; subst hy
    exact hpc.2.2 x hx b rfl
  have hnd_r : r.Nodup := by
    rw [List.nodup_append]
    rw [← hpsplit, List.nodup_append] at hpnd
    exact ⟨hpnd.1, hqnd, fun x hx y hy hEq => hdisj x hx (hEq ▸ hy)⟩
  have hhead_r : r.head? = some a := by
    cases hd : p.dropLast with
    | nil =>
      rw [hd] at hpsplit; simp only [List.nil_append] at hpsplit
      have hab : b = a := by
        rw [← hpsplit] at hph; simp at hph; exact hph
      dsimp only [r]; rw [hd, List.nil_append, hqh, hab]
    | cons z rest =>
      have hne_d : p.dropLast ≠ [] := by rw [hd]; exact List.cons_ne_nil z rest
      have h1 : p.dropLast.head? = some a := by
        rw [← hpsplit, List.head?_append_of_ne_nil _ hne_d] at hph; exact hph
      dsimp only [r]; rw [List.head?_append_of_ne_nil _ hne_d]; exact h1
  have hlast_r : r.getLast? = some c := by
    dsimp only [r]; rw [List.getLast?_append_of_ne_nil _ hq_ne]; exact hql
  have hmem_r : ∀ x, x ∈ r ↔ x ∈ p ∨ x ∈ q := by
    intro x
    simp only [r, List.mem_append]
    constructor
    · rintro (h | h)
      · exact Or.inl (List.mem_of_mem_dropLast h)
      · exact Or.inr h
    · rintro (h | h)
      · rw [← hpsplit, List.mem_append, List.mem_singleton] at h
        rcases h with h1 | rfl
        · exact Or.inl h1
        · exact Or.inr (List.mem_of_head? hqh)
      · exact Or.inr h
  exact ⟨hch_r, hnd_r, hhead_r, hlast_r, hmem_r⟩

/-- Any 3 distinct branch vertices of `H` form a cycle avoiding the 4th branch vertex and its 3 incident paths. -/
lemma K4Data.triangle {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∃ c : G.Walk (H.φ i) (H.φ i), c.IsCycle ∧
      ∀ v ∈ c.support, v = H.φ i ∨ v = H.φ j ∨ v = H.φ k ∨
        v ∈ H.int i j hij ∨ v ∈ H.int j k hjk ∨ v ∈ H.int i k hik := by
  set p := H.path i j hij
  set q := H.path j k hjk
  have hp_drop_disj : ∀ x ∈ p.dropLast, x ∉ q := by
    intro x hx hxq
    have hx_ne_j : x ≠ H.φ j := by
      have hp_ne : p ≠ [] := by intro h; have h1 : p.head? = some (H.φ i) := H.path_head? i j hij; rw [h] at h1; simp at h1
      have hlast : p.getLast hp_ne = H.φ j := by
        have := H.path_getLast? i j hij; rw [List.getLast?_eq_some_getLast hp_ne] at this; exact Option.some.inj this
      have hsp := List.dropLast_append_getLast hp_ne; rw [hlast] at hsp
      have hnd : p.Nodup := H.path_nodup i j hij; rw [← hsp, List.nodup_append] at hnd
      exact fun hEq => hnd.2.2 _ hx _ (List.mem_singleton_self _) hEq
    have hxp : x ∈ p := List.mem_of_mem_dropLast hx
    rw [H.mem_path_iff i j hij] at hxp
    rw [H.mem_path_iff j k hjk] at hxq
    rcases hxp with rfl | rfl | hxm
    · rcases hxq with h1 | h2 | h3
      · exact hij (H.φ.injective h1)
      · exact hik (H.φ.injective h2)
      · exact H.int_disj_branch j k hjk h3 i rfl
    · exact hx_ne_j rfl
    · rcases hxq with rfl | rfl | h3
      · exact H.int_disj_branch i j hij hxm j rfl
      · exact H.int_disj_branch i j hij hxm k rfl
      · exact Finset.disjoint_left.mp
          (H.int_disj hij hjk (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hij h1; exact hik h1))
          hxm h3
  obtain ⟨hrc, hrnd, hrh, hrl, hrmem⟩ := path_concat p q (H.φ i) (H.φ j) (H.φ k)
    (H.path_chain i j hij) (H.path_nodup i j hij) (H.path_head? i j hij) (H.path_getLast? i j hij)
    (H.path_chain j k hjk) (H.path_nodup j k hjk) (H.path_head? j k hjk) (H.path_getLast? j k hjk)
    hp_drop_disj
  set r := p.dropLast ++ q
  have hr_len3 : 3 ≤ r.length := by
    have hsub : ({H.φ i, H.φ j, H.φ k} : Finset (Fin n)) ⊆ r.toFinset := by
      intro x hx; rw [List.mem_toFinset, hrmem]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl (List.mem_of_head? (H.path_head? i j hij))
      · exact Or.inr (List.mem_of_head? (H.path_head? j k hjk))
      · exact Or.inr (List.mem_of_getLast? (H.path_getLast? j k hjk))
    have h3 : ({H.φ i, H.φ j, H.φ k} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [H.φ.injective.ne hij, H.φ.injective.ne hik]),
          Finset.card_insert_of_notMem (by simp [H.φ.injective.ne hjk]), Finset.card_singleton]
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hrnd, h3] at this; exact this
  have hdisj_ik : Disjoint r.tail.dropLast.toFinset (H.path i k hik).tail.dropLast.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [List.mem_toFinset] at hv1 hv2
    have hv_r : v ∈ r := mem_of_mem_tail_dropLast hv1
    have hv_ik : v ∈ H.int i k hik := List.mem_toFinset.mpr hv2
    rw [hrmem] at hv_r
    rcases hv_r with hvp | hvq
    · rw [H.mem_path_iff i j hij] at hvp
      rcases hvp with rfl | rfl | hxm
      · exact H.int_disj_branch i k hik hv_ik i rfl
      · exact H.int_disj_branch i k hik hv_ik j rfl
      · exact Finset.disjoint_left.mp
          (H.int_disj hij hik (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hjk h2; exact hik h1))
          hxm hv_ik
    · rw [H.mem_path_iff j k hjk] at hvq
      rcases hvq with rfl | rfl | hxm
      · exact H.int_disj_branch i k hik hv_ik j rfl
      · exact H.int_disj_branch i k hik hv_ik k rfl
      · exact Finset.disjoint_left.mp
          (H.int_disj hjk hik (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hij h1.symm; exact hjk h1))
          hxm hv_ik
  obtain ⟨c, hc, hmemc⟩ := cycle_of_two_paths r (H.path i k hik) (H.φ i) (H.φ k)
    (H.φ.injective.ne hik) hrc hrnd hrh hrl
    (H.path_chain i k hik) (H.path_nodup i k hik) (H.path_head? i k hik) (H.path_getLast? i k hik)
    hdisj_ik (Or.inl hr_len3)
  refine ⟨c, hc, fun v hv => ?_⟩
  rw [hmemc, hrmem] at hv
  rcases hv with (hvp | hvq) | hvik
  · rw [H.mem_path_iff i j hij] at hvp; tauto
  · rw [H.mem_path_iff j k hjk] at hvq; tauto
  · rw [H.mem_path_iff i k hik] at hvik; tauto

/-- A 4-cycle `i - j - k - l - i` in `H` avoids `H.int i k` and `H.int j l`. -/
lemma K4Data.quad {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j k l : Fin 4)
    (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l) (hli : l ≠ i) (hik : i ≠ k) (hjl : j ≠ l) :
    ∃ c : G.Walk (H.φ i) (H.φ i), c.IsCycle ∧
      ∀ v ∈ c.support, v ∉ H.int i k hik ∧ v ∉ H.int j l hjl := by
  -- Build two internally disjoint paths from φ i to φ k: p = P_{ij} ++ P_{jk} and q = P_{il} ++ P_{lk}!
  have build_two : ∀ (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
      ∃ r : List (Fin n), r.IsChain G.Adj ∧ r.Nodup ∧ r.head? = some (H.φ a) ∧
        r.getLast? = some (H.φ c) ∧ 3 ≤ r.length ∧
        ∀ v, v ∈ r ↔ v = H.φ a ∨ v = H.φ b ∨ v = H.φ c ∨ v ∈ H.int a b hab ∨ v ∈ H.int b c hbc := by
    intro a b c hab hbc hac
    set p := H.path a b hab; set q := H.path b c hbc
    have hdisj : ∀ x ∈ p.dropLast, x ∉ q := by
      intro x hx hxq
      have hx_ne : x ≠ H.φ b := by
        have hp_ne : p ≠ [] := by intro h; have h1 : p.head? = some (H.φ a) := H.path_head? a b hab; rw [h] at h1; simp at h1
        have hlast : p.getLast hp_ne = H.φ b := by
          have := H.path_getLast? a b hab; rw [List.getLast?_eq_some_getLast hp_ne] at this; exact Option.some.inj this
        have hsp := List.dropLast_append_getLast hp_ne; rw [hlast] at hsp
        have hnd : p.Nodup := H.path_nodup a b hab; rw [← hsp, List.nodup_append] at hnd
        exact fun hEq => hnd.2.2 _ hx _ (List.mem_singleton_self _) hEq
      have hxp := List.mem_of_mem_dropLast hx
      rw [H.mem_path_iff a b hab] at hxp; rw [H.mem_path_iff b c hbc] at hxq
      rcases hxp with rfl | rfl | hxm
      · rcases hxq with h1 | h2 | h3
        · exact hab (H.φ.injective h1)
        · exact hac (H.φ.injective h2)
        · exact H.int_disj_branch b c hbc h3 a rfl
      · exact hx_ne rfl
      · rcases hxq with rfl | rfl | h3
        · exact H.int_disj_branch a b hab hxm b rfl
        · exact H.int_disj_branch a b hab hxm c rfl
        · exact Finset.disjoint_left.mp
            (H.int_disj hab hbc (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hab h1; exact hac h1))
            hxm h3
    obtain ⟨hrc, hrnd, hrh, hrl, hrmem⟩ := path_concat p q (H.φ a) (H.φ b) (H.φ c)
      (H.path_chain a b hab) (H.path_nodup a b hab) (H.path_head? a b hab) (H.path_getLast? a b hab)
      (H.path_chain b c hbc) (H.path_nodup b c hbc) (H.path_head? b c hbc) (H.path_getLast? b c hbc) hdisj
    refine ⟨p.dropLast ++ q, hrc, hrnd, hrh, hrl, ?_, fun v => ?_⟩
    · have hsub : ({H.φ a, H.φ b, H.φ c} : Finset (Fin n)) ⊆ (p.dropLast ++ q).toFinset := by
        intro x hx; rw [List.mem_toFinset, hrmem]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inl (List.mem_of_head? (H.path_head? a b hab))
        · exact Or.inr (List.mem_of_head? (H.path_head? b c hbc))
        · exact Or.inr (List.mem_of_getLast? (H.path_getLast? b c hbc))
      have h3 : ({H.φ a, H.φ b, H.φ c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [H.φ.injective.ne hab, H.φ.injective.ne hac]),
            Finset.card_insert_of_notMem (by simp [H.φ.injective.ne hbc]), Finset.card_singleton]
      have := Finset.card_le_card hsub; rw [List.toFinset_card_of_nodup hrnd, h3] at this; exact this
    · rw [hrmem, H.mem_path_iff a b hab, H.mem_path_iff b c hbc]; tauto
  obtain ⟨r1, hr1c, hr1nd, hr1h, hr1l, hr1len, hr1m⟩ := build_two i j k hij hjk hik
  obtain ⟨r2, hr2c, hr2nd, hr2h, hr2l, _, hr2m⟩ := build_two i l k hli.symm hkl.symm hik
  have hdisj : Disjoint r1.tail.dropLast.toFinset r2.tail.dropLast.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [List.mem_toFinset] at hv1 hv2
    have hne_i : v ≠ H.φ i := by
      cases hr : r1 with
      | nil => rw [hr] at hr1h; simp at hr1h
      | cons z t =>
        rw [hr] at hr1h hr1nd hv1; simp at hr1h; subst z
        rw [List.nodup_cons] at hr1nd; simp at hv1
        exact fun hEq => hr1nd.1 (hEq ▸ List.mem_of_mem_dropLast hv1)
    have hne_k : v ≠ H.φ k := by
      have hne1 : r1 ≠ [] := by intro h; rw [h] at hr1h; simp at hr1h
      have hlast1 : r1.getLast hne1 = H.φ k := by rw [List.getLast?_eq_some_getLast hne1] at hr1l; exact Option.some.inj hr1l
      have hsp := List.dropLast_append_getLast hne1; rw [hlast1] at hsp
      rw [← hsp, List.nodup_append] at hr1nd
      have hdl : v ∈ r1.dropLast := by
        cases hr : r1 with
        | nil => exact absurd hr hne1
        | cons z t =>
          rw [hr] at hv1; cases t with | nil => simp at hv1 | cons w t' =>
            simp only [List.tail_cons] at hv1; simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil w t'), hv1]
      exact fun hEq => hr1nd.2.2 _ hdl _ (List.mem_singleton_self _) hEq
    have h1 := (hr1m v).mp (mem_of_mem_tail_dropLast hv1)
    have h2 := (hr2m v).mp (mem_of_mem_tail_dropLast hv2)
    have hnot_ed : ∀ a b c d (hab : a ≠ b) (hcd : c ≠ d),
        ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) → ∀ x ∈ H.int a b hab, x ∉ H.int c d hcd := by
      intro a b c d hab hcd hne x hx1 hx2
      exact Finset.disjoint_left.mp (H.int_disj hab hcd (by rw [ne_eq, k4Edge_eq_iff]; exact hne)) hx1 hx2
    rcases h1 with h | rfl | h | h | h
    · exact hne_i h
    · rcases h2 with h | h | h | h | h
      · exact hij (H.φ.injective h.symm)
      · exact hjl (H.φ.injective h)
      · exact hjk (H.φ.injective h)
      · exact H.int_disj_branch i l hli.symm h j rfl
      · exact H.int_disj_branch l k hkl.symm h j rfl
    · exact hne_k h
    · rcases h2 with h2 | h2 | h2 | h2 | h2
      · exact H.int_disj_branch i j hij h i h2
      · exact H.int_disj_branch i j hij h l h2
      · exact H.int_disj_branch i j hij h k h2
      · exact hnot_ed i j i l hij hli.symm (by rintro (⟨_, h'⟩ | ⟨h', _⟩); exact hjl h'; exact hli h'.symm) v h h2
      · exact hnot_ed i j l k hij hkl.symm (by rintro (⟨h', _⟩ | ⟨h', _⟩); exact hli h'.symm; exact hik h') v h h2
    · rcases h2 with h2 | h2 | h2 | h2 | h2
      · exact H.int_disj_branch j k hjk h i h2
      · exact H.int_disj_branch j k hjk h l h2
      · exact H.int_disj_branch j k hjk h k h2
      · exact hnot_ed j k i l hjk hli.symm (by rintro (⟨h', _⟩ | ⟨h', _⟩); exact hij h'.symm; exact hjl h') v h h2
      · exact hnot_ed j k l k hjk hkl.symm (by rintro (⟨h', _⟩ | ⟨h', _⟩); exact hjl h'; exact hjk h') v h h2
  obtain ⟨c, hc, hmemc⟩ := cycle_of_two_paths r1 r2 (H.φ i) (H.φ k)
    (H.φ.injective.ne hik) hr1c hr1nd hr1h hr1l hr2c hr2nd hr2h hr2l hdisj (Or.inl hr1len)
  refine ⟨c, hc, fun v hv => ?_⟩
  rw [hmemc, hr1m, hr2m] at hv
  have avoid_int : ∀ a b (hab : a ≠ b) (h1 : k4Edge i j hij ≠ k4Edge a b hab)
      (h2 : k4Edge j k hjk ≠ k4Edge a b hab) (h3 : k4Edge i l hli.symm ≠ k4Edge a b hab)
      (h4 : k4Edge l k hkl.symm ≠ k4Edge a b hab), v ∉ H.int a b hab := by
    intro a b hab h1 h2 h3 h4 hvab
    rcases hv with (rfl | rfl | rfl | hm | hm) | (rfl | rfl | rfl | hm | hm)
    · exact H.int_disj_branch a b hab hvab i rfl
    · exact H.int_disj_branch a b hab hvab j rfl
    · exact H.int_disj_branch a b hab hvab k rfl
    · exact Finset.disjoint_left.mp (H.int_disj hij hab h1) hm hvab
    · exact Finset.disjoint_left.mp (H.int_disj hjk hab h2) hm hvab
    · exact H.int_disj_branch a b hab hvab i rfl
    · exact H.int_disj_branch a b hab hvab l rfl
    · exact H.int_disj_branch a b hab hvab k rfl
    · exact Finset.disjoint_left.mp (H.int_disj hli.symm hab h3) hm hvab
    · exact Finset.disjoint_left.mp (H.int_disj hkl.symm hab h4) hm hvab
  constructor
  · exact avoid_int i k hik
      (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨_, h⟩ | ⟨h, _⟩); exact hjk h; exact hik h)
      (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩); exact hij h.symm; exact hjk h)
      (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨_, h⟩ | ⟨h, _⟩); exact hkl h.symm; exact hik h)
      (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩); exact hli h; exact hkl h.symm)
  · exact avoid_int j l hjl
      (k4Edge_ne_of_not_mem hij hjl (Or.inl ⟨hij, hli.symm⟩))
      (k4Edge_ne_of_not_mem hjk hjl (Or.inr ⟨hjk.symm, hkl⟩))
      (k4Edge_ne_of_not_mem hli.symm hjl (Or.inl ⟨hij, hli.symm⟩))
      (k4Edge_ne_of_not_mem hkl.symm hjl (Or.inr ⟨hjk.symm, hkl⟩))

/-- Split `H.path i j` at an interior vertex `x ∈ H.int i j`. -/
lemma K4Data.path_split {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j : Fin 4) (hij : i ≠ j) {x : Fin n} (hx : x ∈ H.int i j hij) :
    ∃ (pL pR : List (Fin n)),
      pL.IsChain G.Adj ∧ pL.Nodup ∧ pL.head? = some (H.φ i) ∧ pL.getLast? = some x ∧
      pR.IsChain G.Adj ∧ pR.Nodup ∧ pR.head? = some x ∧ pR.getLast? = some (H.φ j) ∧
      (∀ v ∈ pL, v = H.φ i ∨ v ∈ H.int i j hij) ∧
      (∀ v ∈ pR, v = H.φ j ∨ v ∈ H.int i j hij) ∧
      (∀ v ∈ pL, v ∈ pR → v = x) ∧
      (∀ v ∈ pL.tail.dropLast, v ∈ H.int i j hij ∧ v ≠ x) ∧
      (∀ v ∈ pR.tail.dropLast, v ∈ H.int i j hij ∧ v ≠ x) := by
  set L := H.path i j hij
  have hnd : L.Nodup := H.path_nodup i j hij
  have hch : L.IsChain G.Adj := H.path_chain i j hij
  have hh : L.head? = some (H.φ i) := H.path_head? i j hij
  have hl : L.getLast? = some (H.φ j) := H.path_getLast? i j hij
  have hxL : x ∈ L := mem_of_mem_tail_dropLast (List.mem_toFinset.mp hx)
  obtain ⟨m, hm, hmx⟩ := List.getElem_of_mem hxL
  have hneL : L ≠ [] := by intro h; rw [h] at hm; simp at hm
  have hm0 : m ≠ 0 := by
    intro h0; subst h0
    have : L.head? = some (L[0]'hm) := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hm]
    rw [hh, hmx] at this
    exact H.int_disj_branch i j hij hx i (Option.some.inj this.symm)
  have hml : m ≠ L.length - 1 := by
    intro h1
    have : L.getLast? = some (L[m]'hm) := by
      rw [List.getLast?_eq_some_getLast hneL, List.getLast_eq_getElem]; congr 2; omega
    rw [hl, hmx] at this
    exact H.int_disj_branch i j hij hx j (Option.some.inj this.symm)
  let pL := listSlice L 0 m
  let pR := listSlice L m (L.length - 1)
  have hL_inj : ∀ a b (ha : a < L.length) (hb : b < L.length), L[a]'ha = L[b]'hb → a = b :=
    fun a b ha hb h => congr_arg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  refine ⟨pL, pR, listSlice_isChain hch 0 m, listSlice_nodup hnd 0 m, ?_, ?_,
    listSlice_isChain hch m (L.length - 1), listSlice_nodup hnd m (L.length - 1), ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [listSlice_head? L (Nat.zero_le m) hm]
    have : L.head? = some (L[0]'(by omega)) := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rw [← this, hh]
  · rw [listSlice_getLast? L (Nat.zero_le m) hm, hmx]
  · rw [listSlice_head? L (by omega) (by omega), hmx]
  · rw [listSlice_getLast? L (by omega) (by omega)]
    have : L.getLast? = some (L[L.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hneL, List.getLast_eq_getElem]
    rw [← this, hl]
  · intro v hv
    obtain ⟨k, _, hkm, hk, rfl⟩ := (listSlice_mem_iff L (Nat.zero_le m) hm v).mp hv
    have hvL : L[k]'hk ∈ L := List.getElem_mem hk
    rcases (H.mem_path_iff i j hij _).mp hvL with h1 | h2 | h3
    · exact Or.inl h1
    · exfalso
      have : L.getLast? = some (L[L.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast hneL, List.getLast_eq_getElem]
      rw [hl] at this
      have := hL_inj k (L.length - 1) hk (by omega) (h2.trans (Option.some.inj this))
      omega
    · exact Or.inr h3
  · intro v hv
    obtain ⟨k, hkm, _, hk, rfl⟩ := (listSlice_mem_iff L (by omega) (by omega) v).mp hv
    have hvL : L[k]'hk ∈ L := List.getElem_mem hk
    rcases (H.mem_path_iff i j hij _).mp hvL with h1 | h2 | h3
    · exfalso
      have : L.head? = some (L[0]'(by omega)) := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      rw [hh] at this
      have := hL_inj k 0 hk (by omega) (h1.trans (Option.some.inj this))
      omega
    · exact Or.inl h2
    · exact Or.inr h3
  · intro v hvL hvR
    obtain ⟨k1, _, h1, hk1, rfl⟩ := (listSlice_mem_iff L (Nat.zero_le m) hm v).mp hvL
    obtain ⟨k2, h2, _, hk2, hEq⟩ := (listSlice_mem_iff L (by omega) (by omega) _).mp hvR
    have h12 := hL_inj k2 k1 hk2 hk1 hEq
    have : k1 = m := by omega
    subst this; exact hmx
  · intro v hv
    obtain ⟨k, h0k, hkm, hk, rfl⟩ := (listSlice_mem_tail_dropLast_iff hnd (Nat.zero_le m) hm v).mp hv
    have hne_i : L[k]'hk ≠ H.φ i := by
      have : L.head? = some (L[0]'(by omega)) := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      rw [hh] at this
      intro h; have := hL_inj k 0 hk (by omega) (h.trans (Option.some.inj this)); omega
    have hne_j : L[k]'hk ≠ H.φ j := by
      have : L.getLast? = some (L[L.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast hneL, List.getLast_eq_getElem]
      rw [hl] at this
      intro h; have := hL_inj k (L.length - 1) hk (by omega) (h.trans (Option.some.inj this)); omega
    have hne_x : L[k]'hk ≠ x := fun h => by have := hL_inj k m hk hm (h.trans hmx.symm); omega
    exact ⟨List.mem_toFinset.mpr (list_mem_tail_dropLast_of_mem hh hl (List.getElem_mem hk) hne_i hne_j), hne_x⟩
  · intro v hv
    obtain ⟨k, hmk, hkl, hk, rfl⟩ := (listSlice_mem_tail_dropLast_iff hnd (by omega) (by omega) v).mp hv
    have hne_i : L[k]'hk ≠ H.φ i := by
      have : L.head? = some (L[0]'(by omega)) := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      rw [hh] at this
      intro h; have := hL_inj k 0 hk (by omega) (h.trans (Option.some.inj this)); omega
    have hne_j : L[k]'hk ≠ H.φ j := by
      have : L.getLast? = some (L[L.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast hneL, List.getLast_eq_getElem]
      rw [hl] at this
      intro h; have := hL_inj k (L.length - 1) hk (by omega) (h.trans (Option.some.inj this)); omega
    have hne_x : L[k]'hk ≠ x := fun h => by have := hL_inj k m hk hm (h.trans hmx.symm); omega
    exact ⟨List.mem_toFinset.mpr (list_mem_tail_dropLast_of_mem hh hl (List.getElem_mem hk) hne_i hne_j), hne_x⟩

/-- An `H`-avoiding path in `G` between `u, v ∈ H.verts` (all internal vertices outside `H.verts`). -/
def HAvoidPath {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G) (u v : Fin n) (Q : List (Fin n)) : Prop :=
  Q.Nodup ∧ Q.IsChain G.Adj ∧ Q.head? = some u ∧ Q.getLast? = some v ∧
  ∀ w ∈ Q.tail.dropLast, w ∉ H.verts

lemma HAvoidPath.reverse {n : ℕ} {G : SimpleGraph (Fin n)} {H : K4Data G} {u v : Fin n}
    {Q : List (Fin n)} (hQ : HAvoidPath H u v Q) : HAvoidPath H v u Q.reverse :=
  ⟨List.nodup_reverse.mpr hQ.1, chain_reverse (fun h => h.symm) hQ.2.1,
    by rw [head?_reverse_eq_getLast?, hQ.2.2.2.1],
    by rw [getLast?_reverse_eq_head?, hQ.2.2.1],
    fun w hw => hQ.2.2.2.2 w (by rw [tail_dropLast_reverse, List.mem_reverse] at hw; exact hw)⟩

lemma exists_fourth_fin4 (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∃ l : Fin 4, l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik
    | exact ⟨0, by decide, by decide, by decide, fun t => by fin_cases t <;> decide⟩
    | exact ⟨1, by decide, by decide, by decide, fun t => by fin_cases t <;> decide⟩
    | exact ⟨2, by decide, by decide, by decide, fun t => by fin_cases t <;> decide⟩
    | exact ⟨3, by decide, by decide, by decide, fun t => by fin_cases t <;> decide⟩

lemma exists_other_two_fin4 (i j : Fin 4) (hij : i ≠ j) :
    ∃ k l : Fin 4, k < l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧
      ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide, fun t => by fin_cases t <;> decide⟩
    | exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide, fun t => by fin_cases t <;> decide⟩
    | exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, fun t => by fin_cases t <;> decide⟩
    | exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide, fun t => by fin_cases t <;> decide⟩
    | exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, fun t => by fin_cases t <;> decide⟩
    | exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, fun t => by fin_cases t <;> decide⟩

/-- Split `H.path i j` at two distinct interior vertices `x ≠ y ∈ H.int i j`.
Returns either `(i → x, x → y, y → j)` or `(i → y, y → x, x → j)`. -/
lemma K4Data.path_split2 {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (i j : Fin 4) (hij : i ≠ j) {x y : Fin n}
    (hx : x ∈ H.int i j hij) (hy : y ∈ H.int i j hij) (hxy : x ≠ y) :
    ∃ (p1 p2 p3 : List (Fin n)),
      p2.IsChain G.Adj ∧ p2.Nodup ∧ (∀ v ∈ p2, v ∈ H.int i j hij) ∧
      ((p1.IsChain G.Adj ∧ p1.Nodup ∧ p1.head? = some (H.φ i) ∧ p1.getLast? = some x ∧
        p2.head? = some x ∧ p2.getLast? = some y ∧
        p3.IsChain G.Adj ∧ p3.Nodup ∧ p3.head? = some y ∧ p3.getLast? = some (H.φ j) ∧
        (∀ v ∈ p1, v = H.φ i ∨ v ∈ H.int i j hij) ∧
        (∀ v ∈ p3, v = H.φ j ∨ v ∈ H.int i j hij) ∧
        Disjoint p1.toFinset p3.toFinset) ∨
       (p1.IsChain G.Adj ∧ p1.Nodup ∧ p1.head? = some (H.φ i) ∧ p1.getLast? = some y ∧
        p2.head? = some y ∧ p2.getLast? = some x ∧
        p3.IsChain G.Adj ∧ p3.Nodup ∧ p3.head? = some x ∧ p3.getLast? = some (H.φ j) ∧
        (∀ v ∈ p1, v = H.φ i ∨ v ∈ H.int i j hij) ∧
        (∀ v ∈ p3, v = H.φ j ∨ v ∈ H.int i j hij) ∧
        Disjoint p1.toFinset p3.toFinset)) := by
  set L := H.path i j hij
  have hnd : L.Nodup := H.path_nodup i j hij
  have hch : L.IsChain G.Adj := H.path_chain i j hij
  have hh : L.head? = some (H.φ i) := H.path_head? i j hij
  have hl : L.getLast? = some (H.φ j) := H.path_getLast? i j hij
  have hneL : L ≠ [] := by intro h; rw [h] at hh; simp at hh
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hneL
  have hL_inj : ∀ a b (ha : a < L.length) (hb : b < L.length), L[a]'ha = L[b]'hb → a = b :=
    fun a b ha hb h => congr_arg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hL0 : L[0]'hLpos = H.φ i := by
    have : L.head? = some (L[0]'hLpos) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hLpos]
    rw [hh] at this; exact Option.some.inj this.symm
  have hLlast : L[L.length - 1]'(by omega) = H.φ j := by
    have : L.getLast? = some (L[L.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hneL, List.getLast_eq_getElem]
    rw [hl] at this; exact Option.some.inj this.symm
  have hxL : x ∈ L := mem_of_mem_tail_dropLast (List.mem_toFinset.mp hx)
  have hyL : y ∈ L := mem_of_mem_tail_dropLast (List.mem_toFinset.mp hy)
  obtain ⟨mx, hmx, hmx_eq⟩ := List.getElem_of_mem hxL
  obtain ⟨my, hmy, hmy_eq⟩ := List.getElem_of_mem hyL
  have hmx0 : 0 < mx := by
    by_contra h0; have hm0 : mx = 0 := by omega
    have hLmx : L[mx]'hmx = L[0]'hLpos := by congr 1
    exact H.int_disj_branch i j hij hx i (hmx_eq.symm.trans (hLmx.trans hL0))
  have hmxl : mx < L.length - 1 := by
    by_contra h1; have hm_eq : mx = L.length - 1 := by omega
    have hLmx : L[mx]'hmx = L[L.length - 1]'(by omega) := by congr 1
    exact H.int_disj_branch i j hij hx j (hmx_eq.symm.trans (hLmx.trans hLlast))
  have hmy0 : 0 < my := by
    by_contra h0; have hm0 : my = 0 := by omega
    have hLmy : L[my]'hmy = L[0]'hLpos := by congr 1
    exact H.int_disj_branch i j hij hy i (hmy_eq.symm.trans (hLmy.trans hL0))
  have hmyl : my < L.length - 1 := by
    by_contra h1; have hm_eq : my = L.length - 1 := by omega
    have hLmy : L[my]'hmy = L[L.length - 1]'(by omega) := by congr 1
    exact H.int_disj_branch i j hij hy j (hmy_eq.symm.trans (hLmy.trans hLlast))
  have hm_ne : mx ≠ my := fun h => hxy (hmx_eq.symm.trans ((by congr 1 : L[mx]'hmx = L[my]'hmy).trans hmy_eq))
  -- Helper for ordered a < b (0 < a < b < L.length - 1):
  have mk_ord : ∀ (a b : ℕ) (ha0 : 0 < a) (hab : a < b) (hbl : b < L.length - 1)
      (ha : a < L.length) (hb : b < L.length),
      let p1 := listSlice L 0 a
      let p2 := listSlice L a b
      let p3 := listSlice L b (L.length - 1)
      p2.IsChain G.Adj ∧ p2.Nodup ∧ (∀ v ∈ p2, v ∈ H.int i j hij) ∧
      p1.IsChain G.Adj ∧ p1.Nodup ∧ p1.head? = some (H.φ i) ∧ p1.getLast? = some (L[a]'ha) ∧
      p2.head? = some (L[a]'ha) ∧ p2.getLast? = some (L[b]'hb) ∧
      p3.IsChain G.Adj ∧ p3.Nodup ∧ p3.head? = some (L[b]'hb) ∧ p3.getLast? = some (H.φ j) ∧
      (∀ v ∈ p1, v = H.φ i ∨ v ∈ H.int i j hij) ∧
      (∀ v ∈ p3, v = H.φ j ∨ v ∈ H.int i j hij) ∧
      Disjoint p1.toFinset p3.toFinset := by
    intro a b ha0 hab hbl ha hb p1 p2 p3
    have hmem_int : ∀ k (hk0 : 0 < k) (hkl : k < L.length - 1) (hk : k < L.length),
        L[k]'hk ∈ H.int i j hij := by
      intro k hk0 hkl hk
      have hne_i : L[k]'hk ≠ H.φ i := fun h => by have := hL_inj k 0 hk (by omega) (h.trans hL0.symm); omega
      have hne_j : L[k]'hk ≠ H.φ j := fun h => by have := hL_inj k (L.length - 1) hk (by omega) (h.trans hLlast.symm); omega
      exact List.mem_toFinset.mpr (list_mem_tail_dropLast_of_mem hh hl (List.getElem_mem hk) hne_i hne_j)
    refine ⟨listSlice_isChain hch a b, listSlice_nodup hnd a b, ?_,
      listSlice_isChain hch 0 a, listSlice_nodup hnd 0 a,
      by rw [listSlice_head? L (Nat.zero_le a) ha, hL0], listSlice_getLast? L (Nat.zero_le a) ha,
      listSlice_head? L (le_of_lt hab) hb, listSlice_getLast? L (le_of_lt hab) hb,
      listSlice_isChain hch b (L.length - 1), listSlice_nodup hnd b (L.length - 1),
      listSlice_head? L (by omega) (by omega), by rw [listSlice_getLast? L (by omega) (by omega), hLlast],
      ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨k, hka, hkb, hk, rfl⟩ := (listSlice_mem_iff L (le_of_lt hab) hb v).mp hv
      exact hmem_int k (by omega) (by omega) hk
    · intro v hv
      obtain ⟨k, _, hka, hk, rfl⟩ := (listSlice_mem_iff L (Nat.zero_le a) ha v).mp hv
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inl hL0
      · exact Or.inr (hmem_int k (by omega) (by omega) hk)
    · intro v hv
      obtain ⟨k, hkb, _, hk, rfl⟩ := (listSlice_mem_iff L (by omega) (by omega) v).mp hv
      by_cases hkl : k = L.length - 1
      · left; rw [← hLlast]; congr 1
      · exact Or.inr (hmem_int k (by omega) (by omega) hk)
    · rw [Finset.disjoint_left]
      intro v hv1 hv3
      rw [List.mem_toFinset] at hv1 hv3
      obtain ⟨k1, _, h1, hk1, rfl⟩ := (listSlice_mem_iff L (Nat.zero_le a) ha v).mp hv1
      obtain ⟨k3, h3, _, hk3, hEq⟩ := (listSlice_mem_iff L (by omega) (by omega) _).mp hv3
      have := hL_inj k3 k1 hk3 hk1 hEq; omega
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · obtain ⟨h2c, h2nd, h2m, h1c, h1nd, h1h, h1l, h2h, h2l, h3c, h3nd, h3h, h3l, h1m, h3m, hdisj⟩ :=
      mk_ord mx my hmx0 hlt hmyl hmx hmy
    exact ⟨listSlice L 0 mx, listSlice L mx my, listSlice L my (L.length - 1),
      h2c, h2nd, h2m, Or.inl ⟨h1c, h1nd, h1h, h1l.trans (congr_arg some hmx_eq),
        h2h.trans (congr_arg some hmx_eq), h2l.trans (congr_arg some hmy_eq),
        h3c, h3nd, h3h.trans (congr_arg some hmy_eq), h3l, h1m, h3m, hdisj⟩⟩
  · obtain ⟨h2c, h2nd, h2m, h1c, h1nd, h1h, h1l, h2h, h2l, h3c, h3nd, h3h, h3l, h1m, h3m, hdisj⟩ :=
      mk_ord my mx hmy0 hgt hmxl hmy hmx
    exact ⟨listSlice L 0 my, listSlice L my mx, listSlice L mx (L.length - 1),
      h2c, h2nd, h2m, Or.inr ⟨h1c, h1nd, h1h, h1l.trans (congr_arg some hmy_eq),
        h2h.trans (congr_arg some hmy_eq), h2l.trans (congr_arg some hmx_eq),
        h3c, h3nd, h3h.trans (congr_arg some hmx_eq), h3l, h1m, h3m, hdisj⟩⟩

/-- Forbidden Bridge 1: No `H`-avoiding path `Q` connects two distinct vertices of `H.path i j`
when at least one is internal to `H.path i j`, unless `Q` is just an edge already on `H.path i j`. -/
lemma no_hAvoid_same_path {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (hNo2 : NoTwoDisjointCycles G) (i j : Fin 4) (hij : i ≠ j)
    {u v : Fin n} (hu : u ∈ H.path i j hij) (hv : v ∈ H.path i j hij) (huv : u ≠ v)
    (hint : u ∈ H.int i j hij ∨ v ∈ H.int i j hij)
    {Q : List (Fin n)} (hQ : HAvoidPath H u v Q)
    (hnot_edge : 3 ≤ Q.length ∨
      ((u, v) ∉ (H.path i j hij).zip (H.path i j hij).tail ∧
       (v, u) ∉ (H.path i j hij).zip (H.path i j hij).tail)) :
    False := by
  set L := H.path i j hij
  have hnd : L.Nodup := H.path_nodup i j hij
  have hch : L.IsChain G.Adj := H.path_chain i j hij
  have hh : L.head? = some (H.φ i) := H.path_head? i j hij
  have hl : L.getLast? = some (H.φ j) := H.path_getLast? i j hij
  have hneL : L ≠ [] := by intro h; rw [h] at hh; simp at hh
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hneL
  have hL_inj : ∀ a b (ha : a < L.length) (hb : b < L.length), L[a]'ha = L[b]'hb → a = b :=
    fun a b ha hb h => congr_arg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hL0 : L[0]'hLpos = H.φ i := by
    have : L.head? = some (L[0]'hLpos) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hLpos]
    rw [hh] at this; exact Option.some.inj this.symm
  have hLlast : L[L.length - 1]'(by omega) = H.φ j := by
    have : L.getLast? = some (L[L.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hneL, List.getLast_eq_getElem]
    rw [hl] at this; exact Option.some.inj this.symm
  -- Helper assuming idx a < idx b and HAvoidPath H L[a] L[b] R:
  have ordered_contra : ∀ (a b : ℕ) (hab : a < b) (ha : a < L.length) (hb : b < L.length)
      (hnot_both : ¬ (a = 0 ∧ b = L.length - 1))
      (R : List (Fin n)) (hR : HAvoidPath H (L[a]'ha) (L[b]'hb) R)
      (hR_len : 3 ≤ R.length ∨ a + 2 ≤ b), False := by
    intro a b hab ha hb hnot_both R hR hR_len
    let S := listSlice L a b
    have hdisj : Disjoint S.tail.dropLast.toFinset R.tail.dropLast.toFinset := by
      rw [Finset.disjoint_left]
      intro w hwS hwR
      rw [List.mem_toFinset] at hwS hwR
      have hwL : w ∈ L := by
        obtain ⟨k, _, _, hk, rfl⟩ := (listSlice_mem_iff L (le_of_lt hab) hb w).mp (mem_of_mem_tail_dropLast hwS)
        exact List.getElem_mem hk
      have hwH : w ∈ H.verts := by
        rcases (H.mem_path_iff i j hij w).mp hwL with rfl | rfl | hm
        · exact H.branch_mem_verts i
        · exact H.branch_mem_verts j
        · exact H.int_subset_verts i j hij hm
      exact hR.2.2.2.2 w hwR hwH
    have hlen_or : 3 ≤ S.length ∨ 3 ≤ R.length := by
      rcases hR_len with h | h
      · exact Or.inr h
      · left; rw [listSlice_length L (le_of_lt hab) hb]; omega
    have hab_ne : L[a]'ha ≠ L[b]'hb := fun h => by have := hL_inj a b ha hb h; omega
    obtain ⟨c₁, hc₁, hmem₁⟩ := cycle_of_two_paths S R (L[a]'ha) (L[b]'hb) hab_ne
      (listSlice_isChain hch a b) (listSlice_nodup hnd a b)
      (listSlice_head? L (le_of_lt hab) hb) (listSlice_getLast? L (le_of_lt hab) hb)
      hR.2.1 hR.1 hR.2.2.1 hR.2.2.2.1 hdisj hlen_or
    obtain ⟨k, l, hkl_lt, hki, hkj, hli, hlj, _⟩ := exists_other_two_fin4 i j hij
    have hkl : k ≠ l := hkl_lt.ne
    have hc1_sub : ∀ w ∈ c₁.support, w ∈ S ∨ w ∈ R.tail.dropLast := by
      intro w hw
      rcases (hmem₁ w).mp hw with hwS | hwR
      · exact Or.inl hwS
      · rcases mem_list_eq_head_or_last_or_mid hR.2.2.1 hR.2.2.2.1 hwR with rfl | rfl | hm
        · exact Or.inl (List.mem_of_head? (listSlice_head? L (le_of_lt hab) hb))
        · exact Or.inl (List.mem_of_getLast? (listSlice_getLast? L (le_of_lt hab) hb))
        · exact Or.inr hm
    have tri_kill : ∀ (x y : Fin 4) (hxy : x ≠ y) (hxk : x ≠ k) (hxl : x ≠ l)
        (hyk : y ≠ k) (hyl : y ≠ l) (heq_xy : k4Edge x y hxy = k4Edge i j hij)
        (hS_sub : ∀ w ∈ S, w = H.φ y ∨ w ∈ H.int x y hxy), False := by
      intro x y hxy hxk hxl hyk hyl _ hS_sub
      obtain ⟨c₂, hc₂, hmem₂⟩ := H.triangle x k l hxk hkl hxl
      obtain ⟨w, hw1, hw2⟩ := hNo2 _ _ c₁ c₂ hc₁ hc₂
      have hw2' := hmem₂ w hw2
      have hw2H : w ∈ H.verts := by
        rcases hw2' with rfl | rfl | rfl | hm | hm | hm
        · exact H.branch_mem_verts x
        · exact H.branch_mem_verts k
        · exact H.branch_mem_verts l
        · exact H.int_subset_verts x k hxk hm
        · exact H.int_subset_verts k l hkl hm
        · exact H.int_subset_verts x l hxl hm
      rcases hc1_sub w hw1 with hwS | hwR
      · rcases hS_sub w hwS with rfl | hwm
        · rcases hw2' with h | h | h | hm | hm | hm
          · exact hxy.symm (H.φ.injective h)
          · exact hyk (H.φ.injective h)
          · exact hyl (H.φ.injective h)
          · exact H.int_disj_branch x k hxk hm y rfl
          · exact H.int_disj_branch k l hkl hm y rfl
          · exact H.int_disj_branch x l hxl hm y rfl
        · rcases hw2' with rfl | rfl | rfl | hm | hm | hm
          · exact H.int_disj_branch x y hxy hwm x rfl
          · exact H.int_disj_branch x y hxy hwm k rfl
          · exact H.int_disj_branch x y hxy hwm l rfl
          · exact Finset.disjoint_left.mp
              (H.int_disj hxy hxk (k4Edge_ne_of_not_mem hxy hxk (Or.inr ⟨hxy.symm, hyk⟩)))
              hwm hm
          · exact Finset.disjoint_left.mp
              (H.int_disj hxy hkl (k4Edge_ne_of_not_mem hxy hkl (Or.inl ⟨hxk, hxl⟩)))
              hwm hm
          · exact Finset.disjoint_left.mp
              (H.int_disj hxy hxl (k4Edge_ne_of_not_mem hxy hxl (Or.inr ⟨hxy.symm, hyl⟩)))
              hwm hm
      · exact hR.2.2.2.2 w hwR hw2H
    by_cases ha0 : 0 < a
    · refine tri_kill i j hij hki.symm hli.symm hkj.symm hlj.symm rfl fun w hwS => ?_
      obtain ⟨m, hma, _, hm, rfl⟩ := (listSlice_mem_iff L (le_of_lt hab) hb w).mp hwS
      rcases (H.mem_path_iff i j hij _).mp (List.getElem_mem hm) with h1 | h2 | h3
      · exfalso; have := hL_inj m 0 hm (by omega) (h1.trans hL0.symm); omega
      · exact Or.inl h2
      · exact Or.inr h3
    · have hbl : b < L.length - 1 := by omega
      refine tri_kill j i hij.symm hkj.symm hlj.symm hki.symm hli.symm (k4Edge_symm i j hij) fun w hwS => ?_
      obtain ⟨m, _, hmb, hm, rfl⟩ := (listSlice_mem_iff L (le_of_lt hab) hb w).mp hwS
      rcases (H.mem_path_iff i j hij _).mp (List.getElem_mem hm) with h1 | h2 | h3
      · exact Or.inl h1
      · exfalso; have := hL_inj m (L.length - 1) hm (by omega) (h2.trans hLlast.symm); omega
      · exact Or.inr (by rw [H.int_symm]; exact h3)
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hv
  have hab_ne : a ≠ b := fun h => huv (by congr 1)
  have hzip_step : ∀ m (hm1 : m + 1 < L.length), (L[m]'(by omega), L[m + 1]'hm1) ∈ L.zip L.tail := by
    intro m hm1
    have hlt_zip : m < (L.zip L.tail).length := by simp; omega
    have heq : (L.zip L.tail)[m]'hlt_zip = (L[m]'(by omega), L[m + 1]'hm1) := by
      simp [List.getElem_zip, List.getElem_tail]
    rw [← heq]; exact List.getElem_mem hlt_zip
  have hnot_both_endpoints : ∀ p q (hp : p < L.length) (hq : q < L.length),
      (L[p]'hp ∈ H.int i j hij ∨ L[q]'hq ∈ H.int i j hij) → ¬ (p = 0 ∧ q = L.length - 1) := by
    intro p q hp hq hor ⟨hp0, hql⟩
    rcases hor with hp_i | hq_i
    · subst hp0; exact H.int_disj_branch i j hij hp_i i hL0
    · exact H.int_disj_branch i j hij hq_i j (by rw [← hLlast]; congr 1)
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · have hR_len : 3 ≤ Q.length ∨ a + 2 ≤ b := by
      rcases hnot_edge with h3 | ⟨h1, _⟩
      · exact Or.inl h3
      · right; by_contra hle; have hba : b = a + 1 := by omega
        have hz := hzip_step a (by omega)
        have : L[a + 1]'(by omega) = L[b]'hb := by congr 1; omega
        rw [this] at hz; exact h1 hz
    exact ordered_contra a b hlt ha hb (hnot_both_endpoints a b ha hb hint) Q hQ hR_len
  · have hR_len : 3 ≤ Q.reverse.length ∨ b + 2 ≤ a := by
      rcases hnot_edge with h3 | ⟨_, h2⟩
      · exact Or.inl (by simp [h3])
      · right; by_contra hle; have hab1 : a = b + 1 := by omega
        have hz := hzip_step b (by omega)
        have : L[b + 1]'(by omega) = L[a]'ha := by congr 1; omega
        rw [this] at hz; exact h2 hz
    exact ordered_contra b a hgt hb ha (hnot_both_endpoints b a hb ha hint.symm) Q.reverse hQ.reverse hR_len

/-- Forbidden Bridge 2: No `H`-avoiding path `Q` connects `u ∈ H.int i j` to `v ∈ H.int i k`
for distinct `i, j, k`. -/
lemma no_hAvoid_adj_int {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (hNo2 : NoTwoDisjointCycles G) (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {u v : Fin n} (hu : u ∈ H.int i j hij) (hv : v ∈ H.int i k hik)
    {Q : List (Fin n)} (hQ : HAvoidPath H u v Q) : False := by
  obtain ⟨p1, _, hp1c, hp1nd, hp1h, hp1l, _, _, _, _, hp1m, _, _, _, _⟩ := H.path_split i j hij hu
  obtain ⟨p2, _, hp2c, hp2nd, hp2h, hp2l, _, _, _, _, hp2m, _, _, _, _⟩ := H.path_split i k hik hv
  have hdisj_ij_ik : Disjoint (H.int i j hij) (H.int i k hik) :=
    H.int_disj hij hik (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨_, h⟩ | ⟨h, _⟩); exact hjk h; exact hik h)
  have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj_ij_ik hu (h ▸ hv)
  have hp1_drop_disj : ∀ x ∈ p1.dropLast, x ∉ Q := by
    intro x hx hxQ
    have hx_ne_u : x ≠ u := by
      have hne : p1 ≠ [] := by intro h; rw [h] at hp1h; simp at hp1h
      have hlast : p1.getLast hne = u := by rw [List.getLast?_eq_some_getLast hne] at hp1l; exact Option.some.inj hp1l
      have hsp := List.dropLast_append_getLast hne; rw [hlast] at hsp
      rw [← hsp, List.nodup_append] at hp1nd
      exact fun hEq => hp1nd.2.2 _ hx _ (List.mem_singleton_self _) hEq
    have hxp : x ∈ p1 := List.mem_of_mem_dropLast hx
    have hxH : x ∈ H.verts := by
      rcases hp1m x hxp with rfl | hm
      · exact H.branch_mem_verts i
      · exact H.int_subset_verts i j hij hm
    rcases mem_list_eq_head_or_last_or_mid hQ.2.2.1 hQ.2.2.2.1 hxQ with rfl | hxv | hm
    · exact hx_ne_u rfl
    · subst x
      rcases hp1m v hxp with h1 | h2
      · exact H.int_disj_branch i k hik hv i h1
      · exact Finset.disjoint_left.mp hdisj_ij_ik h2 hv
    · exact hQ.2.2.2.2 x hm hxH
  obtain ⟨hrc, hrnd, hrh, hrl, hrmem⟩ := path_concat p1 Q (H.φ i) u v
    hp1c hp1nd hp1h hp1l hQ.2.1 hQ.1 hQ.2.2.1 hQ.2.2.2.1 hp1_drop_disj
  set r := p1.dropLast ++ Q
  have hlen_r3 : 3 ≤ r.length := by
    have hsub : ({H.φ i, u, v} : Finset (Fin n)) ⊆ r.toFinset := by
      intro w hw; rw [List.mem_toFinset, hrmem]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inl (List.mem_of_head? hp1h)
      · exact Or.inr (List.mem_of_head? hQ.2.2.1)
      · exact Or.inr (List.mem_of_getLast? hQ.2.2.2.1)
    have h3 : ({H.φ i, u, v} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [(H.int_disj_branch i j hij hu i).symm, (H.int_disj_branch i k hik hv i).symm]),
          Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hrnd, h3] at this; exact this
  have hdisj_rp2 : Disjoint r.tail.dropLast.toFinset p2.tail.dropLast.toFinset := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [List.mem_toFinset] at hw1 hw2
    have hwp2 : w ∈ p2 := mem_of_mem_tail_dropLast hw2
    have hne_i : w ≠ H.φ i := by
      cases hp : p2 with
      | nil => rw [hp] at hp2h; simp at hp2h
      | cons z t =>
        rw [hp] at hp2h hp2nd hw2; simp at hp2h; subst z
        rw [List.nodup_cons] at hp2nd; simp at hw2
        exact fun hEq => hp2nd.1 (hEq ▸ List.mem_of_mem_dropLast hw2)
    have hne_v : w ≠ v := by
      have hne : p2 ≠ [] := by intro h; rw [h] at hp2h; simp at hp2h
      have hlast : p2.getLast hne = v := by rw [List.getLast?_eq_some_getLast hne] at hp2l; exact Option.some.inj hp2l
      have hsp := List.dropLast_append_getLast hne; rw [hlast] at hsp
      rw [← hsp, List.nodup_append] at hp2nd
      have hdl : w ∈ p2.dropLast := by
        cases hp : p2 with
        | nil => exact absurd hp hne
        | cons z t =>
          rw [hp] at hw2; cases t with | nil => simp at hw2 | cons a t' =>
            simp only [List.tail_cons] at hw2; simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil a t'), hw2]
      exact fun hEq => hp2nd.2.2 _ hdl _ (List.mem_singleton_self _) hEq
    have hw_ik : w ∈ H.int i k hik := by
      rcases hp2m w hwp2 with rfl | hm
      · exact absurd rfl hne_i
      · exact hm
    have hwr : w ∈ r := mem_of_mem_tail_dropLast hw1
    rw [hrmem] at hwr
    rcases hwr with hwp1 | hwQ
    · rcases hp1m w hwp1 with rfl | hm
      · exact hne_i rfl
      · exact Finset.disjoint_left.mp hdisj_ij_ik hm hw_ik
    · rcases mem_list_eq_head_or_last_or_mid hQ.2.2.1 hQ.2.2.2.1 hwQ with rfl | rfl | hm
      · exact Finset.disjoint_left.mp hdisj_ij_ik hu hw_ik
      · exact hne_v rfl
      · exact hQ.2.2.2.2 w hm (H.int_subset_verts i k hik hw_ik)
  obtain ⟨c₁, hc₁, hmem₁⟩ := cycle_of_two_paths r p2 (H.φ i) v
    (H.int_disj_branch i k hik hv i).symm hrc hrnd hrh hrl hp2c hp2nd hp2h hp2l hdisj_rp2 (Or.inl hlen_r3)
  obtain ⟨l, hli, hlj, hlk, _⟩ := exists_fourth_fin4 i j k hij hjk hik
  obtain ⟨c₂, hc₂, hmem₂⟩ := H.triangle j k l hjk hlk.symm hlj.symm
  obtain ⟨w, hw1, hw2⟩ := hNo2 _ _ c₁ c₂ hc₁ hc₂
  have hw2' := hmem₂ w hw2
  have hw2H : w ∈ H.verts := by
    rcases hw2' with rfl | rfl | rfl | hm | hm | hm
    · exact H.branch_mem_verts j
    · exact H.branch_mem_verts k
    · exact H.branch_mem_verts l
    · exact H.int_subset_verts j k hjk hm
    · exact H.int_subset_verts k l hlk.symm hm
    · exact H.int_subset_verts j l hlj.symm hm
  have hkill_in : ∀ (a b : Fin 4) (hab : a ≠ b) (h1 : k4Edge a b hab ≠ k4Edge j k hjk)
      (h2 : k4Edge a b hab ≠ k4Edge k l hlk.symm) (h3 : k4Edge a b hab ≠ k4Edge j l hlj.symm),
      w ∈ H.int a b hab → False := by
    intro a b hab h1 h2 h3 hwm
    rcases hw2' with rfl | rfl | rfl | hm | hm | hm
    · exact H.int_disj_branch a b hab hwm j rfl
    · exact H.int_disj_branch a b hab hwm k rfl
    · exact H.int_disj_branch a b hab hwm l rfl
    · exact Finset.disjoint_left.mp (H.int_disj hab hjk h1) hwm hm
    · exact Finset.disjoint_left.mp (H.int_disj hab hlk.symm h2) hwm hm
    · exact Finset.disjoint_left.mp (H.int_disj hab hlj.symm h3) hwm hm
  have hkill_i : w = H.φ i → False := by
    rintro rfl
    rcases hw2' with h | h | h | hm | hm | hm
    · exact hij (H.φ.injective h)
    · exact hik (H.φ.injective h)
    · exact hli.symm (H.φ.injective h)
    · exact H.int_disj_branch j k hjk hm i rfl
    · exact H.int_disj_branch k l hlk.symm hm i rfl
    · exact H.int_disj_branch j l hlj.symm hm i rfl
  have hkill_ij : w ∈ H.int i j hij → False := hkill_in i j hij
    (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩); exact hij h; exact hik h)
    (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩); exact hik h; exact hli.symm h)
    (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩); exact hij h; exact hli.symm h)
  have hkill_ik : w ∈ H.int i k hik → False := hkill_in i k hik
    (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩); exact hij h; exact hik h)
    (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩); exact hik h; exact hli.symm h)
    (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩); exact hij h; exact hli.symm h)
  rw [hmem₁, hrmem] at hw1
  rcases hw1 with (hwp1 | hwQ) | hwp2
  · rcases hp1m w hwp1 with h | h
    · exact hkill_i h
    · exact hkill_ij h
  · rcases mem_list_eq_head_or_last_or_mid hQ.2.2.1 hQ.2.2.2.1 hwQ with rfl | rfl | hm
    · exact hkill_ij hu
    · exact hkill_ik hv
    · exact hQ.2.2.2.2 w hm hw2H
  · rcases hp2m w hwp2 with h | h
    · exact hkill_i h
    · exact hkill_ik h

/-- Forbidden Bridge 3: No `H`-avoiding path `Q` connects `u ∈ H.int i j` to `v ∈ H.int k l`
for all-distinct `i, j, k, l` (produces a `K₃,₃`-subdivision). -/
lemma no_hAvoid_opp_int {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (hNoK : ¬ HasKuratowski G) (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {u v : Fin n} (hu : u ∈ H.int i j hij) (hv : v ∈ H.int k l hkl)
    {Q : List (Fin n)} (hQ : HAvoidPath H u v Q) : False := by
  apply hNoK; right
  obtain ⟨p_iu, p_uj, hiu_c, hiu_nd, hiu_h, hiu_l, huj_c, huj_nd, huj_h, huj_l,
    hiu_m, huj_m, hiu_uj, hiu_mid, huj_mid⟩ := H.path_split i j hij hu
  obtain ⟨p_kv, p_vl, hkv_c, hkv_nd, hkv_h, hkv_l, hvl_c, hvl_nd, hvl_h, hvl_l,
    hkv_m, hvl_m, hkv_vl, hkv_mid, hvl_mid⟩ := H.path_split k l hkl hv
  have hdisj_opp : Disjoint (H.int i j hij) (H.int k l hkl) :=
    H.int_disj hij hkl (by rw [ne_eq, k4Edge_eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩); exact hik h; exact hil h)
  have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj_opp hu (h ▸ hv)
  let φFun : Fin 6 → Fin n := ![H.φ i, H.φ j, v, H.φ k, H.φ l, u]
  have hφ_inj : Function.Injective φFun := by
    intro a b h
    fin_cases a <;> fin_cases b <;> dsimp [φFun] at h ⊢
    all_goals
      first
      | rfl
      | exact absurd (H.φ.injective h) hij
      | exact absurd (H.φ.injective h) hij.symm
      | exact absurd (H.φ.injective h) hik
      | exact absurd (H.φ.injective h) hik.symm
      | exact absurd (H.φ.injective h) hil
      | exact absurd (H.φ.injective h) hil.symm
      | exact absurd (H.φ.injective h) hjk
      | exact absurd (H.φ.injective h) hjk.symm
      | exact absurd (H.φ.injective h) hjl
      | exact absurd (H.φ.injective h) hjl.symm
      | exact absurd (H.φ.injective h) hkl
      | exact absurd (H.φ.injective h) hkl.symm
      | exact absurd h.symm (H.int_disj_branch i j hij hu _)
      | exact absurd h (H.int_disj_branch i j hij hu _)
      | exact absurd h.symm (H.int_disj_branch k l hkl hv _)
      | exact absurd h (H.int_disj_branch k l hkl hv _)
      | exact absurd h huv
      | exact absurd h.symm huv
  let φ33 : Fin 6 ↪ Fin n := ⟨φFun, hφ_inj⟩
  -- 9 paths for K33 edges (a < 3 ≤ b):
  let P33 : Edge K33 → List (Fin n) := fun e =>
    if e.val = (0, 3) then H.path i k hik
    else if e.val = (0, 4) then H.path i l hil
    else if e.val = (0, 5) then p_iu
    else if e.val = (1, 3) then H.path j k hjk
    else if e.val = (1, 4) then H.path j l hjl
    else if e.val = (1, 5) then p_uj.reverse
    else if e.val = (2, 3) then p_kv.reverse
    else if e.val = (2, 4) then p_vl
    else Q.reverse
  -- Tag each vertex in the 9 interiors by Fin 9:
  -- 0: H.int i k, 1: H.int i l, 2: p_iu.tail.dropLast, 3: H.int j k, 4: H.int j l,
  -- 5: p_uj.tail.dropLast, 6: p_kv.tail.dropLast, 7: p_vl.tail.dropLast, 8: Q.tail.dropLast
  have hmid_mem : ∀ (e : Edge K33) (w : Fin n), w ∈ (P33 e).tail.dropLast →
      (e.val = (0, 3) ∧ w ∈ H.int i k hik) ∨
      (e.val = (0, 4) ∧ w ∈ H.int i l hil) ∨
      (e.val = (0, 5) ∧ w ∈ p_iu.tail.dropLast) ∨
      (e.val = (1, 3) ∧ w ∈ H.int j k hjk) ∨
      (e.val = (1, 4) ∧ w ∈ H.int j l hjl) ∨
      (e.val = (1, 5) ∧ w ∈ p_uj.tail.dropLast) ∨
      (e.val = (2, 3) ∧ w ∈ p_kv.tail.dropLast) ∨
      (e.val = (2, 4) ∧ w ∈ p_vl.tail.dropLast) ∨
      (e.val = (2, 5) ∧ w ∈ Q.tail.dropLast) := by
    intro e w hw
    rcases e with ⟨⟨a, b⟩, hlt, hadj⟩
    fin_cases a <;> fin_cases b <;> simp [K33] at hlt hadj
    · exact Or.inl ⟨rfl, List.mem_toFinset.mpr hw⟩
    · exact Or.inr (Or.inl ⟨rfl, List.mem_toFinset.mpr hw⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, List.mem_toFinset.mpr hw⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, List.mem_toFinset.mpr hw⟩))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))))
      change w ∈ p_uj.reverse.tail.dropLast at hw; rw [tail_dropLast_reverse, List.mem_reverse] at hw; exact hw
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))))))
      change w ∈ p_kv.reverse.tail.dropLast at hw; rw [tail_dropLast_reverse, List.mem_reverse] at hw; exact hw
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩)))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)))))))
      change w ∈ Q.reverse.tail.dropLast at hw; rw [tail_dropLast_reverse, List.mem_reverse] at hw; exact hw
  have hpiu_puj : ∀ w, w ∈ p_iu.tail.dropLast → w ∈ p_uj.tail.dropLast → False := fun w h1 h2 =>
    (hiu_mid w h1).2 (hiu_uj w (mem_of_mem_tail_dropLast h1) (mem_of_mem_tail_dropLast h2))
  have hpkv_pvl : ∀ w, w ∈ p_kv.tail.dropLast → w ∈ p_vl.tail.dropLast → False := fun w h1 h2 =>
    (hkv_mid w h1).2 (hkv_vl w (mem_of_mem_tail_dropLast h1) (mem_of_mem_tail_dropLast h2))
  -- Map each interior vertex w to its unique Edge K33!
  have hunique_edge : ∀ (e : Edge K33) (w : Fin n), w ∈ (P33 e).tail.dropLast →
      ∀ (e' : Edge K33), w ∈ (P33 e').tail.dropLast → e = e' := by
    -- Tag w by which H.int (or outside H.verts) it lies in, plus p_iu vs p_uj and p_kv vs p_vl!
    let etag : Fin n → Fin 9 := fun w =>
      if w ∈ H.int i k hik then 0
      else if w ∈ H.int i l hil then 1
      else if w ∈ p_iu.tail.dropLast then 2
      else if w ∈ H.int j k hjk then 3
      else if w ∈ H.int j l hjl then 4
      else if w ∈ p_uj.tail.dropLast then 5
      else if w ∈ p_kv.tail.dropLast then 6
      else if w ∈ p_vl.tail.dropLast then 7
      else 8
    have hdisj6 : ∀ (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d),
        ((a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d)) → ∀ w ∈ H.int a b hab, w ∉ H.int c d hcd := by
      intro a b c d hab hcd hne w h1 h2
      exact Finset.disjoint_left.mp (H.int_disj hab hcd (k4Edge_ne_of_not_mem hab hcd hne)) h1 h2
    have htag : ∀ (e : Edge K33) (w : Fin n), w ∈ (P33 e).tail.dropLast →
        (etag w = 0 ∧ e.val = (0, 3)) ∨ (etag w = 1 ∧ e.val = (0, 4)) ∨
        (etag w = 2 ∧ e.val = (0, 5)) ∨ (etag w = 3 ∧ e.val = (1, 3)) ∨
        (etag w = 4 ∧ e.val = (1, 4)) ∨ (etag w = 5 ∧ e.val = (1, 5)) ∨
        (etag w = 6 ∧ e.val = (2, 3)) ∨ (etag w = 7 ∧ e.val = (2, 4)) ∨
        (etag w = 8 ∧ e.val = (2, 5)) := by
      intro e w hw
      rcases hmid_mem e w hw with ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩
      · exact Or.inl ⟨by simp [etag, h], he⟩
      · have h0 : w ∉ H.int i k hik := hdisj6 i l i k hil hik (Or.inr ⟨hil.symm, hkl.symm⟩) w h
        exact Or.inr (Or.inl ⟨by simp [etag, h0, h], he⟩)
      · have hij_w := (hiu_mid w h).1
        have h0 : w ∉ H.int i k hik := hdisj6 i j i k hij hik (Or.inr ⟨hij.symm, hjk⟩) w hij_w
        have h1 : w ∉ H.int i l hil := hdisj6 i j i l hij hil (Or.inr ⟨hij.symm, hjl⟩) w hij_w
        exact Or.inr (Or.inr (Or.inl ⟨by simp [etag, h0, h1, h], he⟩))
      · have h0 : w ∉ H.int i k hik := hdisj6 j k i k hjk hik (Or.inl ⟨hij.symm, hjk⟩) w h
        have h1 : w ∉ H.int i l hil := hdisj6 j k i l hjk hil (Or.inl ⟨hij.symm, hjl⟩) w h
        have h2 : w ∉ p_iu.tail.dropLast := fun h' => hdisj6 j k i j hjk hij (Or.inr ⟨hik.symm, hjk.symm⟩) w h (hiu_mid w h').1
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [etag, h0, h1, h2, h], he⟩)))
      · have h0 : w ∉ H.int i k hik := hdisj6 j l i k hjl hik (Or.inl ⟨hij.symm, hjk⟩) w h
        have h1 : w ∉ H.int i l hil := hdisj6 j l i l hjl hil (Or.inl ⟨hij.symm, hjl⟩) w h
        have h2 : w ∉ p_iu.tail.dropLast := fun h' => hdisj6 j l i j hjl hij (Or.inr ⟨hil.symm, hjl.symm⟩) w h (hiu_mid w h').1
        have h3 : w ∉ H.int j k hjk := hdisj6 j l j k hjl hjk (Or.inr ⟨hjl.symm, hkl.symm⟩) w h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [etag, h0, h1, h2, h3, h], he⟩))))
      · have hij_w := (huj_mid w h).1
        have h0 : w ∉ H.int i k hik := hdisj6 i j i k hij hik (Or.inr ⟨hij.symm, hjk⟩) w hij_w
        have h1 : w ∉ H.int i l hil := hdisj6 i j i l hij hil (Or.inr ⟨hij.symm, hjl⟩) w hij_w
        have h2 : w ∉ p_iu.tail.dropLast := fun h' => hpiu_puj w h' h
        have h3 : w ∉ H.int j k hjk := hdisj6 i j j k hij hjk (Or.inl ⟨hij, hik⟩) w hij_w
        have h4 : w ∉ H.int j l hjl := hdisj6 i j j l hij hjl (Or.inl ⟨hij, hil⟩) w hij_w
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [etag, h0, h1, h2, h3, h4, h], he⟩)))))
      · have hkl_w := (hkv_mid w h).1
        have h0 : w ∉ H.int i k hik := hdisj6 k l i k hkl hik (Or.inr ⟨hil.symm, hkl.symm⟩) w hkl_w
        have h1 : w ∉ H.int i l hil := hdisj6 k l i l hkl hil (Or.inl ⟨hik.symm, hkl⟩) w hkl_w
        have h2 : w ∉ p_iu.tail.dropLast := fun h' => Finset.disjoint_left.mp hdisj_opp (hiu_mid w h').1 hkl_w
        have h3 : w ∉ H.int j k hjk := hdisj6 k l j k hkl hjk (Or.inr ⟨hjl.symm, hkl.symm⟩) w hkl_w
        have h4 : w ∉ H.int j l hjl := hdisj6 k l j l hkl hjl (Or.inl ⟨hjk.symm, hkl⟩) w hkl_w
        have h5 : w ∉ p_uj.tail.dropLast := fun h' => Finset.disjoint_left.mp hdisj_opp (huj_mid w h').1 hkl_w
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [etag, h0, h1, h2, h3, h4, h5, h], he⟩))))))
      · have hkl_w := (hvl_mid w h).1
        have h0 : w ∉ H.int i k hik := hdisj6 k l i k hkl hik (Or.inr ⟨hil.symm, hkl.symm⟩) w hkl_w
        have h1 : w ∉ H.int i l hil := hdisj6 k l i l hkl hil (Or.inl ⟨hik.symm, hkl⟩) w hkl_w
        have h2 : w ∉ p_iu.tail.dropLast := fun h' => Finset.disjoint_left.mp hdisj_opp (hiu_mid w h').1 hkl_w
        have h3 : w ∉ H.int j k hjk := hdisj6 k l j k hkl hjk (Or.inr ⟨hjl.symm, hkl.symm⟩) w hkl_w
        have h4 : w ∉ H.int j l hjl := hdisj6 k l j l hkl hjl (Or.inl ⟨hjk.symm, hkl⟩) w hkl_w
        have h5 : w ∉ p_uj.tail.dropLast := fun h' => Finset.disjoint_left.mp hdisj_opp (huj_mid w h').1 hkl_w
        have h6 : w ∉ p_kv.tail.dropLast := fun h' => hpkv_pvl w h' h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [etag, h0, h1, h2, h3, h4, h5, h6, h], he⟩)))))))
      · have hnotH : w ∉ H.verts := hQ.2.2.2.2 w h
        have h0 : w ∉ H.int i k hik := fun h' => hnotH (H.int_subset_verts i k hik h')
        have h1 : w ∉ H.int i l hil := fun h' => hnotH (H.int_subset_verts i l hil h')
        have h2 : w ∉ p_iu.tail.dropLast := fun h' => hnotH (H.int_subset_verts i j hij (hiu_mid w h').1)
        have h3 : w ∉ H.int j k hjk := fun h' => hnotH (H.int_subset_verts j k hjk h')
        have h4 : w ∉ H.int j l hjl := fun h' => hnotH (H.int_subset_verts j l hjl h')
        have h5 : w ∉ p_uj.tail.dropLast := fun h' => hnotH (H.int_subset_verts i j hij (huj_mid w h').1)
        have h6 : w ∉ p_kv.tail.dropLast := fun h' => hnotH (H.int_subset_verts k l hkl (hkv_mid w h').1)
        have h7 : w ∉ p_vl.tail.dropLast := fun h' => hnotH (H.int_subset_verts k l hkl (hvl_mid w h').1)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [etag, h0, h1, h2, h3, h4, h5, h6, h7], he⟩)))))))
    intro e w hw e' hw'
    have hval_of_etag : ∀ f : Edge K33, ∀ z ∈ (P33 f).tail.dropLast,
        f.val = match etag z with
          | 0 => (0, 3) | 1 => (0, 4) | 2 => (0, 5) | 3 => (1, 3) | 4 => (1, 4)
          | 5 => (1, 5) | 6 => (2, 3) | 7 => (2, 4) | 8 => (2, 5) := by
      intro f z hz
      rcases htag f z hz with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
        ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ <;> simp [h, he]
    exact Subtype.ext ((hval_of_etag e w hw).trans (hval_of_etag e' w hw').symm)
  refine ⟨φ33, P33, ?_, ?_, ?_⟩
  · intro e
    rcases e with ⟨⟨a, b⟩, hlt, hadj⟩
    fin_cases a <;> fin_cases b <;> simp [K33] at hlt hadj
    · exact ⟨H.path_chain i k hik, H.path_nodup i k hik, H.path_head? i k hik, H.path_getLast? i k hik⟩
    · exact ⟨H.path_chain i l hil, H.path_nodup i l hil, H.path_head? i l hil, H.path_getLast? i l hil⟩
    · exact ⟨hiu_c, hiu_nd, hiu_h, hiu_l⟩
    · exact ⟨H.path_chain j k hjk, H.path_nodup j k hjk, H.path_head? j k hjk, H.path_getLast? j k hjk⟩
    · exact ⟨H.path_chain j l hjl, H.path_nodup j l hjl, H.path_head? j l hjl, H.path_getLast? j l hjl⟩
    · exact ⟨chain_reverse (fun h => h.symm) huj_c, List.nodup_reverse.mpr huj_nd,
        by dsimp [P33, φ33, φFun]; rw [head?_reverse_eq_getLast?, huj_l],
        by dsimp [P33, φ33, φFun]; rw [getLast?_reverse_eq_head?, huj_h]⟩
    · exact ⟨chain_reverse (fun h => h.symm) hkv_c, List.nodup_reverse.mpr hkv_nd,
        by dsimp [P33, φ33, φFun]; rw [head?_reverse_eq_getLast?, hkv_l],
        by dsimp [P33, φ33, φFun]; rw [getLast?_reverse_eq_head?, hkv_h]⟩
    · exact ⟨hvl_c, hvl_nd, hvl_h, hvl_l⟩
    · exact ⟨hQ.reverse.2.1, hQ.reverse.1, hQ.reverse.2.2.1, hQ.reverse.2.2.2.1⟩
  · intro e w hw
    rintro ⟨t, ht⟩
    have hwt : w = H.φ i ∨ w = H.φ j ∨ w = v ∨ w = H.φ k ∨ w = H.φ l ∨ w = u := by
      fin_cases t <;> simp [φ33, φFun] at ht
      · exact Or.inl ht.symm
      · exact Or.inr (Or.inl ht.symm)
      · exact Or.inr (Or.inr (Or.inl ht.symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ht.symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht.symm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht.symm))))
    have hdisj_int : ∀ (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d),
        ((a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d)) → w ∈ H.int a b hab → w ∈ H.int c d hcd → False := by
      intro a b c d hab hcd hne h1 h2
      exact Finset.disjoint_left.mp (H.int_disj hab hcd (k4Edge_ne_of_not_mem hab hcd hne)) h1 h2
    rcases hmid_mem e w hw with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · rcases hwt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact H.int_disj_branch i k hik h i rfl
      · exact H.int_disj_branch i k hik h j rfl
      · exact hdisj_int i k k l hik hkl (Or.inl ⟨hik, hil⟩) h hv
      · exact H.int_disj_branch i k hik h k rfl
      · exact H.int_disj_branch i k hik h l rfl
      · exact hdisj_int i k i j hik hij (Or.inr ⟨hik.symm, hjk.symm⟩) h hu
    · rcases hwt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact H.int_disj_branch i l hil h i rfl
      · exact H.int_disj_branch i l hil h j rfl
      · exact hdisj_int i l k l hil hkl (Or.inl ⟨hik, hil⟩) h hv
      · exact H.int_disj_branch i l hil h k rfl
      · exact H.int_disj_branch i l hil h l rfl
      · exact hdisj_int i l i j hil hij (Or.inr ⟨hil.symm, hjl.symm⟩) h hu
    · obtain ⟨h1, h2⟩ := hiu_mid w h
      rcases hwt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact H.int_disj_branch i j hij h1 i rfl
      · exact H.int_disj_branch i j hij h1 j rfl
      · exact Finset.disjoint_left.mp hdisj_opp h1 hv
      · exact H.int_disj_branch i j hij h1 k rfl
      · exact H.int_disj_branch i j hij h1 l rfl
      · exact h2 rfl
    · rcases hwt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact H.int_disj_branch j k hjk h i rfl
      · exact H.int_disj_branch j k hjk h j rfl
      · exact hdisj_int j k k l hjk hkl (Or.inl ⟨hjk, hjl⟩) h hv
      · exact H.int_disj_branch j k hjk h k rfl
      · exact H.int_disj_branch j k hjk h l rfl
      · exact hdisj_int j k i j hjk hij (Or.inr ⟨hik.symm, hjk.symm⟩) h hu
    · rcases hwt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact H.int_disj_branch j l hjl h i rfl
      · exact H.int_disj_branch j l hjl h j rfl
      · exact hdisj_int j l k l hjl hkl (Or.inl ⟨hjk, hjl⟩) h hv
      · exact H.int_disj_branch j l hjl h k rfl
      · exact H.int_disj_branch j l hjl h l rfl
      · exact hdisj_int j l i j hjl hij (Or.inr ⟨hil.symm, hjl.symm⟩) h hu
    · obtain ⟨h1, h2⟩ := huj_mid w h
      rcases hwt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact H.int_disj_branch i j hij h1 i rfl
      · exact H.int_disj_branch i j hij h1 j rfl
      · exact Finset.disjoint_left.mp hdisj_opp h1 hv
      · exact H.int_disj_branch i j hij h1 k rfl
      · exact H.int_disj_branch i j hij h1 l rfl
      · exact h2 rfl
    · obtain ⟨h1, h2⟩ := hkv_mid w h
      rcases hwt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact H.int_disj_branch k l hkl h1 i rfl
      · exact H.int_disj_branch k l hkl h1 j rfl
      · exact h2 rfl
      · exact H.int_disj_branch k l hkl h1 k rfl
      · exact H.int_disj_branch k l hkl h1 l rfl
      · exact Finset.disjoint_left.mp hdisj_opp hu h1
    · obtain ⟨h1, h2⟩ := hvl_mid w h
      rcases hwt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact H.int_disj_branch k l hkl h1 i rfl
      · exact H.int_disj_branch k l hkl h1 j rfl
      · exact h2 rfl
      · exact H.int_disj_branch k l hkl h1 k rfl
      · exact H.int_disj_branch k l hkl h1 l rfl
      · exact Finset.disjoint_left.mp hdisj_opp hu h1
    · have hnotH := hQ.2.2.2.2 w h
      rcases hwt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnotH (H.branch_mem_verts i)
      · exact hnotH (H.branch_mem_verts j)
      · exact hnotH (H.int_subset_verts k l hkl hv)
      · exact hnotH (H.branch_mem_verts k)
      · exact hnotH (H.branch_mem_verts l)
      · exact hnotH (H.int_subset_verts i j hij hu)
  · intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact hne (hunique_edge e₁ w (List.mem_toFinset.mp hw1) e₂ (List.mem_toFinset.mp hw2))

/-! ### Part 4E: Component Structure, Chord Classification, and Bridge Types -/

noncomputable def K4Data.comp {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (r : Fin n) (hr : r ∈ Finset.univ \ H.verts) : Finset (Fin n) :=
  compIn G (Finset.univ \ H.verts) r hr

noncomputable def K4Data.att {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (r : Fin n) (hr : r ∈ Finset.univ \ H.verts) : Finset (Fin n) :=
  H.verts.filter fun v => ∃ t ∈ H.comp r hr, G.Adj t v

lemma K4Data.comp_disj_verts {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (r : Fin n) (hr : r ∈ Finset.univ \ H.verts) : Disjoint (H.comp r hr) H.verts := by
  rw [Finset.disjoint_left]
  intro w hwC hwH
  exact (Finset.mem_sdiff.mp (compIn_subset hr hwC)).2 hwH

lemma K4Data.comp_acyclic {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (hNo2 : NoTwoDisjointCycles G) (r : Fin n) (hr : r ∈ Finset.univ \ H.verts)
    {u : Fin n} (c : G.Walk u u) (hc : c.IsCycle) :
    ¬ ∀ w ∈ c.support, w ∈ H.comp r hr := by
  intro hsub
  obtain ⟨c₂, hc₂, hmem₂⟩ := H.triangle 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨w, hw1, hw2⟩ := hNo2 _ _ c c₂ hc hc₂
  have hwH : w ∈ H.verts := by
    rcases hmem₂ w hw2 with rfl | rfl | rfl | hm | hm | hm
    · exact H.branch_mem_verts 0
    · exact H.branch_mem_verts 1
    · exact H.branch_mem_verts 2
    · exact H.int_subset_verts 0 1 (by decide) hm
    · exact H.int_subset_verts 1 2 (by decide) hm
    · exact H.int_subset_verts 0 2 (by decide) hm
  exact Finset.disjoint_left.mp (H.comp_disj_verts r hr) (hsub w hw1) hwH

lemma K4Data.exists_cycle_avoid_vertex {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (v : Fin n) (hv : v ∈ H.verts) :
    ∃ (u : Fin n) (c : G.Walk u u), c.IsCycle ∧ v ∉ c.support ∧ ∀ w ∈ c.support, w ∈ H.verts := by
  rcases H.mem_verts_cases hv with ⟨i, rfl⟩ | ⟨i, j, hij, hvm⟩
  · -- Pick the other 3 branch vertices!
    have hex3 : ∃ a b c : Fin 4, a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
      fin_cases i
      · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
    obtain ⟨a, b, c, hai, hbi, hci, hab, hbc, hac⟩ := hex3
    obtain ⟨w, hw, hmem⟩ := H.triangle a b c hab hbc hac
    refine ⟨H.φ a, w, hw, fun hvi => ?_, fun z hz => ?_⟩
    · rcases hmem (H.φ i) hvi with h | h | h | hm | hm | hm
      · exact hai (H.φ.injective h.symm)
      · exact hbi (H.φ.injective h.symm)
      · exact hci (H.φ.injective h.symm)
      · exact H.int_disj_branch a b hab hm i rfl
      · exact H.int_disj_branch b c hbc hm i rfl
      · exact H.int_disj_branch a c hac hm i rfl
    · rcases hmem z hz with rfl | rfl | rfl | hm | hm | hm
      · exact H.branch_mem_verts a
      · exact H.branch_mem_verts b
      · exact H.branch_mem_verts c
      · exact H.int_subset_verts a b hab hm
      · exact H.int_subset_verts b c hbc hm
      · exact H.int_subset_verts a c hac hm
  · obtain ⟨k, l, hkl_lt, hki, hkj, hli, hlj, _⟩ := exists_other_two_fin4 i j hij
    obtain ⟨w, hw, hmem⟩ := H.quad i k j l hki.symm hkj hlj.symm hli hij hkl_lt.ne
    -- Wait: we also need ∀ z ∈ w.support, z ∈ H.verts! Let's prove it using H.triangle i k l?
    -- No, H.triangle i k l ALREADY avoids H.int i j hij!
    -- Wait: H.triangle i k l avoids H.int i j hij AND every vertex of H.triangle i k l is in H.verts!
    obtain ⟨w', hw', hmem'⟩ := H.triangle i k l hki.symm hkl_lt.ne hli.symm
    refine ⟨H.φ i, w', hw', fun hv_in => ?_, fun z hz => ?_⟩
    · rcases hmem' v hv_in with rfl | rfl | rfl | hm | hm | hm
      · exact H.int_disj_branch i j hij hvm i rfl
      · exact H.int_disj_branch i j hij hvm k rfl
      · exact H.int_disj_branch i j hij hvm l rfl
      · exact Finset.disjoint_left.mp
          (H.int_disj hij hki.symm (k4Edge_ne_of_not_mem hij hki.symm (Or.inr ⟨hij.symm, hkj.symm⟩))) hvm hm
      · exact Finset.disjoint_left.mp
          (H.int_disj hij hkl_lt.ne (k4Edge_ne_of_not_mem hij hkl_lt.ne (Or.inl ⟨hki.symm, hli.symm⟩))) hvm hm
      · exact Finset.disjoint_left.mp
          (H.int_disj hij hli.symm (k4Edge_ne_of_not_mem hij hli.symm (Or.inr ⟨hij.symm, hlj.symm⟩))) hvm hm
    · rcases hmem' z hz with rfl | rfl | rfl | hm | hm | hm
      · exact H.branch_mem_verts i
      · exact H.branch_mem_verts k
      · exact H.branch_mem_verts l
      · exact H.int_subset_verts i k hki.symm hm
      · exact H.int_subset_verts k l hkl_lt.ne hm
      · exact H.int_subset_verts i l hli.symm hm

lemma K4Data.comp_unique_edge {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (hNo2 : NoTwoDisjointCycles G) (r : Fin n) (hr : r ∈ Finset.univ \ H.verts)
    {u : Fin n} (hu : u ∈ H.verts) {t₁ t₂ : Fin n}
    (ht₁ : t₁ ∈ H.comp r hr) (ht₂ : t₂ ∈ H.comp r hr)
    (ha₁ : G.Adj t₁ u) (ha₂ : G.Adj t₂ u) : t₁ = t₂ := by
  by_contra hne
  obtain ⟨p, hpnd, hpch, hpT, hph, hpl⟩ := compIn_path hr ht₁ ht₂
  have hlen2 : 2 ≤ p.length := by
    cases p with
    | nil => simp at hph
    | cons x t =>
      cases t with
      | nil => simp at hph hpl; exact absurd (hph.symm.trans hpl) hne
      | cons _ _ => simp
  have hu_not_p : u ∉ p := fun h => Finset.disjoint_left.mp (H.comp_disj_verts r hr) (hpT u h) hu
  have hup_ch : (u :: p).IsChain G.Adj := by
    cases hp : p with
    | nil => rw [hp] at hph; simp at hph
    | cons x t =>
      rw [hp] at hph hpch; simp only [List.head?_cons, Option.some.injEq] at hph; subst x
      exact List.isChain_cons_cons.mpr ⟨ha₁.symm, hpch⟩
  have hup_last : (u :: p).getLast? = some t₂ := by
    have hp_ne : p ≠ [] := by intro h; rw [h] at hph; simp at hph
    rw [List.getLast?_cons_of_ne_nil hp_ne, hpl]
  obtain ⟨c₁, hc₁, hmem₁⟩ := cycle_of_list (u :: p) u t₂ (by simp; omega)
    (List.nodup_cons.mpr ⟨hu_not_p, hpnd⟩) hup_ch rfl hup_last ha₂
  obtain ⟨u₂, c₂, hc₂, hu_not_c2, hc2_H⟩ := H.exists_cycle_avoid_vertex u hu
  obtain ⟨w, hw1, hw2⟩ := hNo2 _ _ c₁ c₂ hc₁ hc₂
  rw [hmem₁, List.mem_cons] at hw1
  rcases hw1 with rfl | hwp
  · exact hu_not_c2 hw2
  · exact Finset.disjoint_left.mp (H.comp_disj_verts r hr) (hpT w hwp) (hc2_H w hw2)

lemma K4Data.comp_att_card_ge_three {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (hNo2 : NoTwoDisjointCycles G)
    (hAvoid : ∀ S : Finset (Fin n), S.card ≤ 2 → HasCycleAvoid G S)
    (hmin : ∀ v : Fin n, 3 ≤ (G.neighborFinset v).card)
    (r : Fin n) (hr : r ∈ Finset.univ \ H.verts) :
    3 ≤ (H.att r hr).card := by
  by_contra hlt; push Not at hlt
  have hle2 : (H.att r hr).card ≤ 2 := by omega
  set T := H.comp r hr
  set A := H.att r hr
  let B := Finset.univ \ (A ∪ T)
  have hT_ne : T.Nonempty := ⟨r, mem_compIn_self hr⟩
  have hT_disj_H : Disjoint T H.verts := H.comp_disj_verts r hr
  have hT_disj_A : Disjoint T A := Disjoint.mono_right (Finset.filter_subset _ _) hT_disj_H
  have hH_card4 : 4 ≤ H.verts.card := by
    have hsub : Finset.univ.image H.φ ⊆ H.verts := Finset.subset_union_left
    have h4 : (Finset.univ.image H.φ).card = 4 := by
      rw [Finset.card_image_of_injective _ H.φ.injective, Finset.card_fin]
    have := Finset.card_le_card hsub; omega
  have hB_ne : B.Nonempty := by
    have hsubA : A ⊆ H.verts := Finset.filter_subset _ _
    have hpos : 0 < (H.verts \ A).card := by
      rw [Finset.card_sdiff_of_subset hsubA]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff] at hw
    refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩⟩
    rw [Finset.mem_union]; rintro (h | h)
    · exact hw.2 h
    · exact Finset.disjoint_left.mp hT_disj_H h hw.1
  have hTB_disj : Disjoint T B := by
    rw [Finset.disjoint_left]; intro w hwT hwB
    exact (Finset.mem_sdiff.mp hwB).2 (Finset.mem_union_right _ hwT)
  have hTB_eq : T ∪ B = Finset.univ \ A := by
    ext w; simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
    constructor
    · rintro (hwT | ⟨hwA, _⟩)
      · exact fun hwA => Finset.disjoint_left.mp hT_disj_A hwT hwA
      · exact hwA
    · intro hwA
      by_cases hwT : w ∈ T
      · exact Or.inl hwT
      · exact Or.inr ⟨hwA, hwT⟩
  obtain ⟨t, htT, w, hwB, htw⟩ := connected_after_del_le_two hNo2 hAvoid hmin A T B hle2 hT_ne hB_ne hTB_disj hTB_eq
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hwB
  by_cases hwH : w ∈ H.verts
  · exact hwB.2.1 (Finset.mem_filter.mpr ⟨hwH, t, htT, htw⟩)
  · exact hwB.2.2 (compIn_closed hr htT (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwH⟩) htw)

lemma K4Data.comp_hAvoidPath {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (r : Fin n) (hr : r ∈ Finset.univ \ H.verts)
    {u v : Fin n} (hu : u ∈ H.att r hr) (hv : v ∈ H.att r hr) (huv : u ≠ v) :
    ∃ Q : List (Fin n), HAvoidPath H u v Q ∧ 3 ≤ Q.length ∧
      ∀ w ∈ Q.tail.dropLast, w ∈ H.comp r hr := by
  obtain ⟨huH, tu, htuT, htu⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvH, tv, htvT, htv⟩ := Finset.mem_filter.mp hv
  obtain ⟨p, hpnd, hpch, hpT, hph, hpl⟩ := compIn_path hr htuT htvT
  have hp_ne : p ≠ [] := by intro h; rw [h] at hph; simp at hph
  have hp_not_u : u ∉ p := fun h => Finset.disjoint_left.mp (H.comp_disj_verts r hr) (hpT u h) huH
  have hp_not_v : v ∉ p := fun h => Finset.disjoint_left.mp (H.comp_disj_verts r hr) (hpT v h) hvH
  let Q := u :: (p ++ [v])
  have hQ_nd : Q.Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨by simp [hp_not_u, huv], hpnd, List.nodup_singleton v, fun a ha b hb hEq => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; subst hEq; exact hp_not_v ha
  have hQ_ch : Q.IsChain G.Adj := by
    have h1 : (p ++ [v]).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hpch, by simp, fun a ha b hb => ?_⟩
      rw [hpl] at ha; simp at ha; subst ha; simp at hb; subst hb; exact htv
    cases hp : p with
    | nil => exact absurd hp hp_ne
    | cons z rest =>
      rw [hp] at hph; simp only [List.head?_cons, Option.some.injEq] at hph; subst z
      dsimp only [Q]; rw [hp, List.cons_append, List.isChain_cons_cons]
      exact ⟨htu.symm, by simpa [hp] using h1⟩
  have hQ_l : Q.getLast? = some v := by
    have hne : p ++ [v] ≠ [] := by simp
    dsimp only [Q]; rw [List.getLast?_cons_of_ne_nil hne]; simp
  have hQ_mid : Q.tail.dropLast = p := by
    dsimp only [Q]; simp
  refine ⟨Q, ⟨hQ_nd, hQ_ch, rfl, hQ_l, fun w hw => ?_⟩, ?_, fun w hw => hpT w (by rwa [hQ_mid] at hw)⟩
  · rw [hQ_mid] at hw
    exact fun hwH => Finset.disjoint_left.mp (H.comp_disj_verts r hr) (hpT w hw) hwH
  · have hp_pos : 1 ≤ p.length := List.length_pos_of_ne_nil hp_ne
    dsimp only [Q]; simp; omega

/-- Helper for `comp_not_all_four_branch`: a star in `T` from `x` to all 4 branch vertices gives `K₅`. -/
lemma K4Data.k5_of_star4 {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (T : Finset (Fin n)) (hT_disj : Disjoint T H.verts) (x : Fin n) (hxT : x ∈ T)
    (R : Fin 4 → List (Fin n))
    (hR : ∀ i : Fin 4, (R i).IsChain G.Adj ∧ (R i).Nodup ∧
      (R i).head? = some (H.φ i) ∧ (R i).getLast? = some x ∧
      ∀ w ∈ (R i).tail.dropLast, w ∈ T ∧ w ≠ x)
    (hR_disj : ∀ i j : Fin 4, i ≠ j →
      Disjoint (R i).tail.dropLast.toFinset (R j).tail.dropLast.toFinset) :
    IsSubdiv K5 G := by
  let φFun : Fin 5 → Fin n := fun k =>
    if h : k.val < 4 then H.φ ⟨k.val, h⟩ else x
  have hφ_inj : Function.Injective φFun := by
    intro a b h
    fin_cases a <;> fin_cases b <;> dsimp [φFun] at h ⊢
    all_goals
      first
      | rfl
      | (have := H.φ.injective h; exact absurd this (by decide))
      | exact absurd (H.branch_mem_verts _) (h ▸ Finset.disjoint_left.mp hT_disj hxT)
      | exact absurd (H.branch_mem_verts _) (h.symm ▸ Finset.disjoint_left.mp hT_disj hxT)
  let φ5 : Fin 5 ↪ Fin n := ⟨φFun, hφ_inj⟩
  let P5 : Edge K5 → List (Fin n) := fun e =>
    if h2 : e.val.2.val < 4 then
      H.path ⟨e.val.1.val, lt_trans e.2.1 h2⟩ ⟨e.val.2.val, h2⟩
        (fun h => e.2.1.ne (Fin.ext (Fin.mk.inj h)))
    else
      R ⟨e.val.1.val, by have := e.2.1; have := e.val.2.isLt; omega⟩
  refine ⟨φ5, P5, ?_, ?_, ?_⟩
  · intro e
    by_cases h2 : e.val.2.val < 4
    · have h1 : e.val.1.val < 4 := lt_trans e.2.1 h2
      have hne : (⟨e.val.1.val, h1⟩ : Fin 4) ≠ ⟨e.val.2.val, h2⟩ :=
        fun h => e.2.1.ne (Fin.ext (Fin.mk.inj h))
      simp only [P5, h2, ↓reduceDIte]
      refine ⟨H.path_chain _ _ hne, H.path_nodup _ _ hne, ?_, ?_⟩
      · rw [H.path_head?]; dsimp [φ5, φFun]; simp [h1]
      · rw [H.path_getLast?]; dsimp [φ5, φFun]; simp [h2]
    · have h1 : e.val.1.val < 4 := by have := e.2.1; have := e.val.2.isLt; omega
      simp only [P5, h2, ↓reduceDIte]
      obtain ⟨hc, hnd, hh, hl, _⟩ := hR ⟨e.val.1.val, h1⟩
      refine ⟨hc, hnd, ?_, ?_⟩
      · rw [hh]; dsimp [φ5, φFun]; simp [h1]
      · rw [hl]; dsimp [φ5, φFun]; simp [h2]
  · intro e w hw
    rintro ⟨k, hk⟩
    by_cases h2 : e.val.2.val < 4
    · simp only [P5, h2, ↓reduceDIte] at hw
      have h1 : e.val.1.val < 4 := lt_trans e.2.1 h2
      have hne : (⟨e.val.1.val, h1⟩ : Fin 4) ≠ ⟨e.val.2.val, h2⟩ :=
        fun h => e.2.1.ne (Fin.ext (Fin.mk.inj h))
      have hwm : w ∈ H.int ⟨e.val.1.val, h1⟩ ⟨e.val.2.val, h2⟩ hne := List.mem_toFinset.mpr hw
      by_cases hk4 : k.val < 4
      · simp only [φ5, Function.Embedding.coeFn_mk, φFun, hk4, ↓reduceDIte] at hk
        exact H.int_disj_branch _ _ hne hwm ⟨k.val, hk4⟩ hk.symm
      · simp only [φ5, Function.Embedding.coeFn_mk, φFun, hk4, ↓reduceDIte] at hk
        exact Finset.disjoint_left.mp hT_disj hxT (hk ▸ H.int_subset_verts _ _ hne hwm)
    · simp only [P5, h2, ↓reduceDIte] at hw
      have h1 : e.val.1.val < 4 := by have := e.2.1; have := e.val.2.isLt; omega
      obtain ⟨hwT, hwx⟩ := (hR ⟨e.val.1.val, h1⟩).2.2.2.2 w hw
      by_cases hk4 : k.val < 4
      · simp only [φ5, Function.Embedding.coeFn_mk, φFun, hk4, ↓reduceDIte] at hk
        exact Finset.disjoint_left.mp hT_disj hwT (hk ▸ H.branch_mem_verts ⟨k.val, hk4⟩)
      · simp only [φ5, Function.Embedding.coeFn_mk, φFun, hk4, ↓reduceDIte] at hk
        exact hwx hk.symm
  · intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [List.mem_toFinset] at hw1 hw2
    by_cases h1 : e₁.val.2.val < 4 <;> by_cases h2 : e₂.val.2.val < 4
    · simp only [P5, h1, h2, ↓reduceDIte] at hw1 hw2
      have ha1 : e₁.val.1.val < 4 := lt_trans e₁.2.1 h1
      have ha2 : e₂.val.1.val < 4 := lt_trans e₂.2.1 h2
      have hne1 : (⟨e₁.val.1.val, ha1⟩ : Fin 4) ≠ ⟨e₁.val.2.val, h1⟩ :=
        fun h => e₁.2.1.ne (Fin.ext (Fin.mk.inj h))
      have hne2 : (⟨e₂.val.1.val, ha2⟩ : Fin 4) ≠ ⟨e₂.val.2.val, h2⟩ :=
        fun h => e₂.2.1.ne (Fin.ext (Fin.mk.inj h))
      have hke : k4Edge ⟨e₁.val.1.val, ha1⟩ ⟨e₁.val.2.val, h1⟩ hne1 ≠
          k4Edge ⟨e₂.val.1.val, ha2⟩ ⟨e₂.val.2.val, h2⟩ hne2 := by
        rw [ne_eq, k4Edge_eq_iff]
        rintro (⟨hp, hq⟩ | ⟨hp, hq⟩)
        · exact hne (Subtype.ext (Prod.ext (Fin.ext (Fin.mk.inj hp)) (Fin.ext (Fin.mk.inj hq))))
        · have hlt1 : e₁.val.1.val < e₁.val.2.val := e₁.2.1
          have hlt2 : e₂.val.1.val < e₂.val.2.val := e₂.2.1
          have hp' : e₁.val.1.val = e₂.val.2.val := Fin.mk.inj hp
          have hq' : e₁.val.2.val = e₂.val.1.val := Fin.mk.inj hq
          omega
      exact Finset.disjoint_left.mp (H.int_disj hne1 hne2 hke)
        (List.mem_toFinset.mpr hw1) (List.mem_toFinset.mpr hw2)
    · simp only [P5, h1, h2, ↓reduceDIte] at hw1 hw2
      have ha1 : e₁.val.1.val < 4 := lt_trans e₁.2.1 h1
      have hne1 : (⟨e₁.val.1.val, ha1⟩ : Fin 4) ≠ ⟨e₁.val.2.val, h1⟩ :=
        fun h => e₁.2.1.ne (Fin.ext (Fin.mk.inj h))
      have ha2 : e₂.val.1.val < 4 := by have := e₂.2.1; have := e₂.val.2.isLt; omega
      exact Finset.disjoint_left.mp hT_disj ((hR ⟨e₂.val.1.val, ha2⟩).2.2.2.2 w hw2).1
        (H.int_subset_verts _ _ hne1 (List.mem_toFinset.mpr hw1))
    · simp only [P5, h1, h2, ↓reduceDIte] at hw1 hw2
      have ha2 : e₂.val.1.val < 4 := lt_trans e₂.2.1 h2
      have hne2 : (⟨e₂.val.1.val, ha2⟩ : Fin 4) ≠ ⟨e₂.val.2.val, h2⟩ :=
        fun h => e₂.2.1.ne (Fin.ext (Fin.mk.inj h))
      have ha1 : e₁.val.1.val < 4 := by have := e₁.2.1; have := e₁.val.2.isLt; omega
      exact Finset.disjoint_left.mp hT_disj ((hR ⟨e₁.val.1.val, ha1⟩).2.2.2.2 w hw1).1
        (H.int_subset_verts _ _ hne2 (List.mem_toFinset.mpr hw2))
    · simp only [P5, h1, h2, ↓reduceDIte] at hw1 hw2
      have ha1 : e₁.val.1.val < 4 := by have := e₁.2.1; have := e₁.val.2.isLt; omega
      have ha2 : e₂.val.1.val < 4 := by have := e₂.2.1; have := e₂.val.2.isLt; omega
      have h12 : (⟨e₁.val.1.val, ha1⟩ : Fin 4) ≠ ⟨e₂.val.1.val, ha2⟩ := by
        intro hEq
        have he1 : e₁.val.2.val = 4 := by have := e₁.val.2.isLt; omega
        have he2 : e₂.val.2.val = 4 := by have := e₂.val.2.isLt; omega
        exact hne (Subtype.ext (Prod.ext (Fin.ext (Fin.mk.inj hEq)) (Fin.ext (he1.trans he2.symm))))
      exact Finset.disjoint_left.mp (hR_disj _ _ h12) (List.mem_toFinset.mpr hw1) (List.mem_toFinset.mpr hw2)

/-- Helper for `comp_not_all_four_branch`: two distinct split vertices `x ≠ y ∈ T` with
`x` connected in `T` to `φ a, φ b, y` and `y` connected in `T` to `φ c, φ d` gives `K₃,₃`
with Left = `{x, φ c, φ d}` and Right = `{y, φ a, φ b}`. -/
lemma K4Data.k33_of_branch_split {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (T : Finset (Fin n)) (hT_disj : Disjoint T H.verts)
    (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (x y : Fin n) (hxT : x ∈ T) (hyT : y ∈ T) (hxy : x ≠ y)
    (q_xa q_xb q_xy q_cy q_dy : List (Fin n))
    (h_xa : q_xa.IsChain G.Adj ∧ q_xa.Nodup ∧ q_xa.head? = some x ∧ q_xa.getLast? = some (H.φ a))
    (h_xb : q_xb.IsChain G.Adj ∧ q_xb.Nodup ∧ q_xb.head? = some x ∧ q_xb.getLast? = some (H.φ b))
    (h_xy : q_xy.IsChain G.Adj ∧ q_xy.Nodup ∧ q_xy.head? = some x ∧ q_xy.getLast? = some y)
    (h_cy : q_cy.IsChain G.Adj ∧ q_cy.Nodup ∧ q_cy.head? = some (H.φ c) ∧ q_cy.getLast? = some y)
    (h_dy : q_dy.IsChain G.Adj ∧ q_dy.Nodup ∧ q_dy.head? = some (H.φ d) ∧ q_dy.getLast? = some y)
    (hmidT : ∀ q ∈ ([q_xa, q_xb, q_xy, q_cy, q_dy] : List (List (Fin n))),
      ∀ w ∈ q.tail.dropLast, w ∈ T ∧ w ≠ x ∧ w ≠ y)
    (hdisj5 : ([q_xa, q_xb, q_xy, q_cy, q_dy] : List (List (Fin n))).Pairwise
      (fun p q => Disjoint p.tail.dropLast.toFinset q.tail.dropLast.toFinset)) :
    IsSubdiv K33 G := by
  let φFun : Fin 6 → Fin n := ![x, H.φ c, H.φ d, y, H.φ a, H.φ b]
  have hφ_inj : Function.Injective φFun := by
    intro p q h
    fin_cases p <;> fin_cases q <;> dsimp [φFun] at h ⊢
    all_goals
      first
      | rfl
      | exact absurd h hxy
      | exact absurd h.symm hxy
      | exact absurd (H.φ.injective h) hab
      | exact absurd (H.φ.injective h) hab.symm
      | exact absurd (H.φ.injective h) hac
      | exact absurd (H.φ.injective h) hac.symm
      | exact absurd (H.φ.injective h) had
      | exact absurd (H.φ.injective h) had.symm
      | exact absurd (H.φ.injective h) hbc
      | exact absurd (H.φ.injective h) hbc.symm
      | exact absurd (H.φ.injective h) hbd
      | exact absurd (H.φ.injective h) hbd.symm
      | exact absurd (H.φ.injective h) hcd
      | exact absurd (H.φ.injective h) hcd.symm
      | exact absurd (H.branch_mem_verts _) (h ▸ Finset.disjoint_left.mp hT_disj hxT)
      | exact absurd (H.branch_mem_verts _) (h.symm ▸ Finset.disjoint_left.mp hT_disj hxT)
      | exact absurd (H.branch_mem_verts _) (h ▸ Finset.disjoint_left.mp hT_disj hyT)
      | exact absurd (H.branch_mem_verts _) (h.symm ▸ Finset.disjoint_left.mp hT_disj hyT)
  let φ33 : Fin 6 ↪ Fin n := ⟨φFun, hφ_inj⟩
  -- 9 paths of K33 (0=x, 1=φ c, 2=φ d; 3=y, 4=φ a, 5=φ b):
  let P33 : Edge K33 → List (Fin n) := fun e =>
    if e.val = (0, 3) then q_xy
    else if e.val = (0, 4) then q_xa
    else if e.val = (0, 5) then q_xb
    else if e.val = (1, 3) then q_cy
    else if e.val = (1, 4) then H.path c a hac.symm
    else if e.val = (1, 5) then H.path c b hbc.symm
    else if e.val = (2, 3) then q_dy
    else if e.val = (2, 4) then H.path d a had.symm
    else H.path d b hbd.symm
  -- Unpack pairwise disjointness of the 5 T-paths:
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hdisj5
  obtain ⟨⟨hd_ab, hd_axy, hd_ac, hd_ad⟩, ⟨hd_bxy, hd_bc, hd_bd⟩, ⟨hd_xyc, hd_xyd⟩, hd_cd⟩ := hdisj5
  have hT_m : ∀ q ∈ ([q_xa, q_xb, q_xy, q_cy, q_dy] : List (List (Fin n))),
      ∀ w ∈ q.tail.dropLast, w ∈ T ∧ w ≠ x ∧ w ≠ y := hmidT
  have hmid_cases : ∀ (e : Edge K33) (w : Fin n), w ∈ (P33 e).tail.dropLast →
      (e.val = (0, 3) ∧ w ∈ q_xy.tail.dropLast) ∨
      (e.val = (0, 4) ∧ w ∈ q_xa.tail.dropLast) ∨
      (e.val = (0, 5) ∧ w ∈ q_xb.tail.dropLast) ∨
      (e.val = (1, 3) ∧ w ∈ q_cy.tail.dropLast) ∨
      (e.val = (1, 4) ∧ w ∈ H.int c a hac.symm) ∨
      (e.val = (1, 5) ∧ w ∈ H.int c b hbc.symm) ∨
      (e.val = (2, 3) ∧ w ∈ q_dy.tail.dropLast) ∨
      (e.val = (2, 4) ∧ w ∈ H.int d a had.symm) ∨
      (e.val = (2, 5) ∧ w ∈ H.int d b hbd.symm) := by
    intro e w hw
    rcases e with ⟨⟨p, q⟩, hlt, hadj⟩
    fin_cases p <;> fin_cases q <;> simp [K33] at hlt hadj
    · exact Or.inl ⟨rfl, hw⟩
    · exact Or.inr (Or.inl ⟨rfl, hw⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, List.mem_toFinset.mpr hw⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, List.mem_toFinset.mpr hw⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, List.mem_toFinset.mpr hw⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, List.mem_toFinset.mpr hw⟩)))))))
  let etag : Fin n → Fin 9 := fun w =>
    if w ∈ q_xy.tail.dropLast then 0
    else if w ∈ q_xa.tail.dropLast then 1
    else if w ∈ q_xb.tail.dropLast then 2
    else if w ∈ q_cy.tail.dropLast then 3
    else if w ∈ q_dy.tail.dropLast then 4
    else if w ∈ H.int c a hac.symm then 5
    else if w ∈ H.int c b hbc.symm then 6
    else if w ∈ H.int d a had.symm then 7
    else 8
  have hnot_T_int : ∀ (u1 u2 : Fin 4) (hu12 : u1 ≠ u2) (w : Fin n),
      w ∈ T → w ∉ H.int u1 u2 hu12 := fun u1 u2 hu12 w hwT hwI =>
    Finset.disjoint_left.mp hT_disj hwT (H.int_subset_verts u1 u2 hu12 hwI)
  have hnot_int_q : ∀ q ∈ ([q_xa, q_xb, q_xy, q_cy, q_dy] : List (List (Fin n))),
      ∀ (u1 u2 : Fin 4) (hu12 : u1 ≠ u2) (w : Fin n), w ∈ H.int u1 u2 hu12 → w ∉ q.tail.dropLast :=
    fun q hq u1 u2 hu12 w hwI hwq => hnot_T_int u1 u2 hu12 w (hT_m q hq w hwq).1 hwI
  have hdisj_int : ∀ (u1 u2 v1 v2 : Fin 4) (hu : u1 ≠ u2) (hv : v1 ≠ v2),
      ((u1 ≠ v1 ∧ u1 ≠ v2) ∨ (u2 ≠ v1 ∧ u2 ≠ v2)) → ∀ w ∈ H.int u1 u2 hu, w ∉ H.int v1 v2 hv :=
    fun u1 u2 v1 v2 hu hv hne w h1 h2 =>
      Finset.disjoint_left.mp (H.int_disj hu hv (k4Edge_ne_of_not_mem hu hv hne)) h1 h2
  have hval_of_etag : ∀ (e : Edge K33) (w : Fin n), w ∈ (P33 e).tail.dropLast →
      e.val = match etag w with
        | 0 => (0, 3) | 1 => (0, 4) | 2 => (0, 5) | 3 => (1, 3) | 4 => (2, 3)
        | 5 => (1, 4) | 6 => (1, 5) | 7 => (2, 4) | 8 => (2, 5) := by
    intro e w hw
    rcases hmid_cases e w hw with ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩
    · simp [etag, h, he]
    · have h0 : w ∉ q_xy.tail.dropLast := fun h' => Finset.disjoint_left.mp hd_axy (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr h')
      simp [etag, h0, h, he]
    · have h0 : w ∉ q_xy.tail.dropLast := fun h' => Finset.disjoint_left.mp hd_bxy (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr h')
      have h1 : w ∉ q_xa.tail.dropLast := fun h' => Finset.disjoint_left.mp hd_ab (List.mem_toFinset.mpr h') (List.mem_toFinset.mpr h)
      simp [etag, h0, h1, h, he]
    · have h0 : w ∉ q_xy.tail.dropLast := fun h' => Finset.disjoint_left.mp hd_xyc (List.mem_toFinset.mpr h') (List.mem_toFinset.mpr h)
      have h1 : w ∉ q_xa.tail.dropLast := fun h' => Finset.disjoint_left.mp hd_ac (List.mem_toFinset.mpr h') (List.mem_toFinset.mpr h)
      have h2 : w ∉ q_xb.tail.dropLast := fun h' => Finset.disjoint_left.mp hd_bc (List.mem_toFinset.mpr h') (List.mem_toFinset.mpr h)
      simp [etag, h0, h1, h2, h, he]
    · have h0 := hnot_int_q q_xy (by simp) c a hac.symm w h
      have h1 := hnot_int_q q_xa (by simp) c a hac.symm w h
      have h2 := hnot_int_q q_xb (by simp) c a hac.symm w h
      have h3 := hnot_int_q q_cy (by simp) c a hac.symm w h
      have h4 := hnot_int_q q_dy (by simp) c a hac.symm w h
      simp [etag, h0, h1, h2, h3, h4, h, he]
    · have h0 := hnot_int_q q_xy (by simp) c b hbc.symm w h
      have h1 := hnot_int_q q_xa (by simp) c b hbc.symm w h
      have h2 := hnot_int_q q_xb (by simp) c b hbc.symm w h
      have h3 := hnot_int_q q_cy (by simp) c b hbc.symm w h
      have h4 := hnot_int_q q_dy (by simp) c b hbc.symm w h
      have h5 := hdisj_int c b c a hbc.symm hac.symm (Or.inr ⟨hbc, hab.symm⟩) w h
      simp [etag, h0, h1, h2, h3, h4, h5, h, he]
    · have h0 : w ∉ q_xy.tail.dropLast := fun h' => Finset.disjoint_left.mp hd_xyd (List.mem_toFinset.mpr h') (List.mem_toFinset.mpr h)
      have h1 : w ∉ q_xa.tail.dropLast := fun h' => Finset.disjoint_left.mp hd_ad (List.mem_toFinset.mpr h') (List.mem_toFinset.mpr h)
      have h2 : w ∉ q_xb.tail.dropLast := fun h' => Finset.disjoint_left.mp hd_bd (List.mem_toFinset.mpr h') (List.mem_toFinset.mpr h)
      have h3 : w ∉ q_cy.tail.dropLast := fun h' => Finset.disjoint_left.mp hd_cd.1 (List.mem_toFinset.mpr h') (List.mem_toFinset.mpr h)
      simp [etag, h0, h1, h2, h3, h, he]
    · have h0 := hnot_int_q q_xy (by simp) d a had.symm w h
      have h1 := hnot_int_q q_xa (by simp) d a had.symm w h
      have h2 := hnot_int_q q_xb (by simp) d a had.symm w h
      have h3 := hnot_int_q q_cy (by simp) d a had.symm w h
      have h4 := hnot_int_q q_dy (by simp) d a had.symm w h
      have h5 := hdisj_int d a c a had.symm hac.symm (Or.inl ⟨hcd.symm, had.symm⟩) w h
      have h6 := hdisj_int d a c b had.symm hbc.symm (Or.inl ⟨hcd.symm, hbd.symm⟩) w h
      simp [etag, h0, h1, h2, h3, h4, h5, h6, h, he]
    · have h0 := hnot_int_q q_xy (by simp) d b hbd.symm w h
      have h1 := hnot_int_q q_xa (by simp) d b hbd.symm w h
      have h2 := hnot_int_q q_xb (by simp) d b hbd.symm w h
      have h3 := hnot_int_q q_cy (by simp) d b hbd.symm w h
      have h4 := hnot_int_q q_dy (by simp) d b hbd.symm w h
      have h5 := hdisj_int d b c a hbd.symm hac.symm (Or.inl ⟨hcd.symm, had.symm⟩) w h
      have h6 := hdisj_int d b c b hbd.symm hbc.symm (Or.inl ⟨hcd.symm, hbd.symm⟩) w h
      have h7 := hdisj_int d b d a hbd.symm had.symm (Or.inr ⟨hbd, hab.symm⟩) w h
      simp [etag, h0, h1, h2, h3, h4, h5, h6, h7, he]
  refine ⟨φ33, P33, ?_, ?_, ?_⟩
  · intro e
    rcases e with ⟨⟨p, q⟩, hlt, hadj⟩
    fin_cases p <;> fin_cases q <;> simp [K33] at hlt hadj
    · exact h_xy
    · exact h_xa
    · exact h_xb
    · exact h_cy
    · exact ⟨H.path_chain c a hac.symm, H.path_nodup c a hac.symm, H.path_head? c a hac.symm, H.path_getLast? c a hac.symm⟩
    · exact ⟨H.path_chain c b hbc.symm, H.path_nodup c b hbc.symm, H.path_head? c b hbc.symm, H.path_getLast? c b hbc.symm⟩
    · exact h_dy
    · exact ⟨H.path_chain d a had.symm, H.path_nodup d a had.symm, H.path_head? d a had.symm, H.path_getLast? d a had.symm⟩
    · exact ⟨H.path_chain d b hbd.symm, H.path_nodup d b hbd.symm, H.path_head? d b hbd.symm, H.path_getLast? d b hbd.symm⟩
  · intro e w hw
    rintro ⟨t, ht⟩
    have hwt : w = x ∨ w = H.φ c ∨ w = H.φ d ∨ w = y ∨ w = H.φ a ∨ w = H.φ b := by
      fin_cases t <;> simp [φ33, φFun] at ht
      · exact Or.inl ht.symm
      · exact Or.inr (Or.inl ht.symm)
      · exact Or.inr (Or.inr (Or.inl ht.symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ht.symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht.symm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht.symm))))
    have kill_T : w ∈ T ∧ w ≠ x ∧ w ≠ y → False := by
      rintro ⟨hwT, hwx, hwy⟩
      rcases hwt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hwx rfl
      · exact Finset.disjoint_left.mp hT_disj hwT (H.branch_mem_verts c)
      · exact Finset.disjoint_left.mp hT_disj hwT (H.branch_mem_verts d)
      · exact hwy rfl
      · exact Finset.disjoint_left.mp hT_disj hwT (H.branch_mem_verts a)
      · exact Finset.disjoint_left.mp hT_disj hwT (H.branch_mem_verts b)
    have kill_I : ∀ u1 u2 (hu : u1 ≠ u2), w ∈ H.int u1 u2 hu → False := by
      intro u1 u2 hu hwI
      rcases hwt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hT_disj hxT (H.int_subset_verts u1 u2 hu hwI)
      · exact H.int_disj_branch u1 u2 hu hwI c rfl
      · exact H.int_disj_branch u1 u2 hu hwI d rfl
      · exact Finset.disjoint_left.mp hT_disj hyT (H.int_subset_verts u1 u2 hu hwI)
      · exact H.int_disj_branch u1 u2 hu hwI a rfl
      · exact H.int_disj_branch u1 u2 hu hwI b rfl
    rcases hmid_cases e w hw with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact kill_T (hT_m q_xy (by simp) w h)
    · exact kill_T (hT_m q_xa (by simp) w h)
    · exact kill_T (hT_m q_xb (by simp) w h)
    · exact kill_T (hT_m q_cy (by simp) w h)
    · exact kill_I c a hac.symm h
    · exact kill_I c b hbc.symm h
    · exact kill_T (hT_m q_dy (by simp) w h)
    · exact kill_I d a had.symm h
    · exact kill_I d b hbd.symm h
  · intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact hne (Subtype.ext ((hval_of_etag e₁ w (List.mem_toFinset.mp hw1)).trans
      (hval_of_etag e₂ w (List.mem_toFinset.mp hw2)).symm))

lemma K4Data.comp_not_all_four_branch {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (hNoK : ¬ HasKuratowski G) (r : Fin n) (hr : r ∈ Finset.univ \ H.verts) :
    ¬ ∀ i : Fin 4, H.φ i ∈ H.att r hr := by
  intro hall
  set T := H.comp r hr
  have hT_disj : Disjoint T H.verts := H.comp_disj_verts r hr
  have get_t : ∀ i : Fin 4, ∃ t ∈ T, G.Adj t (H.φ i) := fun i =>
    let ⟨_, t, ht, hadj⟩ := Finset.mem_filter.mp (hall i); ⟨t, ht, hadj⟩
  obtain ⟨t0, ht0T, ht0⟩ := get_t 0
  obtain ⟨t1, ht1T, ht1⟩ := get_t 1
  obtain ⟨t2, ht2T, ht2⟩ := get_t 2
  obtain ⟨t3, ht3T, ht3⟩ := get_t 3
  -- Build 3-star from x ∈ T to t0, t1, t2:
  obtain ⟨p01, hp01_nd, hp01_ch, hp01_T, hp01_h, hp01_l⟩ := compIn_path hr ht0T ht1T
  obtain ⟨p20, hp20_nd, hp20_ch, hp20_T, hp20_h, hp20_l⟩ := compIn_path hr ht2T ht0T
  have hhit1 : ∃ z ∈ p20, z ∈ p01.toFinset :=
    ⟨t0, List.mem_of_getLast? hp20_l, List.mem_toFinset.mpr (List.mem_of_head? hp01_h)⟩
  obtain ⟨q2, x, hq2_nd, hq2_ch, hq2_sub, hq2_h, hq2_l, hx_p01_f, hq2_disj⟩ :=
    hit_first_in_target p20 t2 p01.toFinset hp20_nd hp20_ch hp20_h hhit1
  have hx_p01 : x ∈ p01 := List.mem_toFinset.mp hx_p01_f
  obtain ⟨ix, hix, hix_eq⟩ := List.getElem_of_mem hx_p01
  have hxT : x ∈ T := hp01_T x hx_p01
  let r0 : List (Fin n) := listSlice p01 0 ix
  let r1 : List (Fin n) := (listSlice p01 ix (p01.length - 1)).reverse
  let r2 : List (Fin n) := q2
  have hp01_inj : ∀ a b (ha : a < p01.length) (hb : b < p01.length), p01[a]'ha = p01[b]'hb → a = b :=
    fun a b ha hb h => congr_arg Fin.val ((List.nodup_iff_injective_getElem.mp hp01_nd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hr0_nd : r0.Nodup := listSlice_nodup hp01_nd 0 ix
  have hr0_ch : r0.IsChain G.Adj := listSlice_isChain hp01_ch 0 ix
  have hr0_h : r0.head? = some t0 := by
    rw [listSlice_head? p01 (Nat.zero_le ix) hix]
    have : p01.head? = some (p01[0]'(by omega)) := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rw [← this, hp01_h]
  have hr0_l : r0.getLast? = some x := by rw [listSlice_getLast? p01 (Nat.zero_le ix) hix, hix_eq]
  have hr0_T : ∀ w ∈ r0, w ∈ T := fun w hw => by
    obtain ⟨m, _, _, hm, rfl⟩ := (listSlice_mem_iff p01 (Nat.zero_le ix) hix w).mp hw
    exact hp01_T _ (List.getElem_mem hm)
  have hr1_nd : r1.Nodup := List.nodup_reverse.mpr (listSlice_nodup hp01_nd ix (p01.length - 1))
  have hr1_ch : r1.IsChain G.Adj := chain_reverse (fun h => h.symm) (listSlice_isChain hp01_ch ix (p01.length - 1))
  have hr1_h : r1.head? = some t1 := by
    rw [head?_reverse_eq_getLast?, listSlice_getLast? p01 (by omega) (by omega)]
    have hne : p01 ≠ [] := by intro h; rw [h] at hix; simp at hix
    have : p01.getLast? = some (p01[p01.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    rw [← this, hp01_l]
  have hr1_l : r1.getLast? = some x := by rw [getLast?_reverse_eq_head?, listSlice_head? p01 (by omega) (by omega), hix_eq]
  have hr1_T : ∀ w ∈ r1, w ∈ T := fun w hw => by
    rw [List.mem_reverse] at hw
    obtain ⟨m, _, _, hm, rfl⟩ := (listSlice_mem_iff p01 (by omega) (by omega) w).mp hw
    exact hp01_T _ (List.getElem_mem hm)
  have hr2_T : ∀ w ∈ r2, w ∈ T := fun w hw => hp20_T w (hq2_sub w hw)
  have hr0_ne_x : ∀ w ∈ r0.dropLast, w ≠ x ∧ ∃ m < ix, ∃ hm : m < p01.length, p01[m]'hm = w := by
    intro w hw
    have hne : r0 ≠ [] := by intro h; rw [h] at hr0_l; simp at hr0_l
    have hlast : r0.getLast hne = x := by rw [List.getLast?_eq_some_getLast hne] at hr0_l; exact Option.some.inj hr0_l
    have hsp := List.dropLast_append_getLast hne; rw [hlast] at hsp
    have hnd' := hr0_nd; rw [← hsp, List.nodup_append] at hnd'
    have hnx : w ≠ x := fun h => hnd'.2.2 _ hw _ (List.mem_singleton_self _) h
    obtain ⟨m, _, hm_le, hm, rfl⟩ := (listSlice_mem_iff p01 (Nat.zero_le ix) hix w).mp (List.mem_of_mem_dropLast hw)
    have hne_ix : m ≠ ix := fun h => hnx (by subst h; exact hix_eq)
    exact ⟨hnx, m, by omega, hm, rfl⟩
  have hr1_ne_x : ∀ w ∈ r1.dropLast, w ≠ x ∧ ∃ m, ix < m ∧ ∃ hm : m < p01.length, p01[m]'hm = w := by
    intro w hw
    have hne : r1 ≠ [] := by intro h; rw [h] at hr1_l; simp at hr1_l
    have hlast : r1.getLast hne = x := by rw [List.getLast?_eq_some_getLast hne] at hr1_l; exact Option.some.inj hr1_l
    have hsp := List.dropLast_append_getLast hne; rw [hlast] at hsp
    have hnd' := hr1_nd; rw [← hsp, List.nodup_append] at hnd'
    have hnx : w ≠ x := fun h => hnd'.2.2 _ hw _ (List.mem_singleton_self _) h
    obtain ⟨m, hm_lo, _, hm, rfl⟩ := (listSlice_mem_iff p01 (by omega) (by omega) w).mp (List.mem_reverse.mp (List.mem_of_mem_dropLast hw))
    have hne_ix : m ≠ ix := fun h => hnx (by subst h; exact hix_eq)
    exact ⟨hnx, m, by omega, hm, rfl⟩
  have hr2_ne_x : ∀ w ∈ r2.dropLast, w ≠ x ∧ w ∉ p01.toFinset := fun w hw =>
    ⟨fun h => hq2_disj w hw (h ▸ hx_p01_f), hq2_disj w hw⟩
  -- Now hit the union (r0 ∪ r1 ∪ r2) from t3!
  obtain ⟨p3x, hp3x_nd, hp3x_ch, hp3x_T, hp3x_h, hp3x_l⟩ := compIn_path hr ht3T hxT
  let U3 : Finset (Fin n) := r0.toFinset ∪ r1.toFinset ∪ r2.toFinset
  have hhit2 : ∃ z ∈ p3x, z ∈ U3 :=
    ⟨x, List.mem_of_getLast? hp3x_l, Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_of_getLast? hr0_l)))⟩
  obtain ⟨q3, y, hq3_nd, hq3_ch, hq3_sub, hq3_h, hq3_l, hyU3, hq3_disj⟩ :=
    hit_first_in_target p3x t3 U3 hp3x_nd hp3x_ch hp3x_h hhit2
  have hq3_T : ∀ w ∈ q3, w ∈ T := fun w hw => hp3x_T w (hq3_sub w hw)
  have hyT : y ∈ T := hq3_T y (List.mem_of_getLast? hq3_l)
  have cons_branch : ∀ (i : Fin 4) (t : Fin n) (s : List (Fin n)) (z : Fin n),
      G.Adj t (H.φ i) → s.IsChain G.Adj → s.Nodup → (∀ w ∈ s, w ∈ T) →
      s.head? = some t → s.getLast? = some z →
      ((H.φ i :: s).IsChain G.Adj ∧ (H.φ i :: s).Nodup ∧
       (H.φ i :: s).head? = some (H.φ i) ∧ (H.φ i :: s).getLast? = some z) := by
    intro i t s z hti hsc hsnd hsT hsh hsl
    have hne : s ≠ [] := by intro h; rw [h] at hsh; simp at hsh
    refine ⟨?_, List.nodup_cons.mpr ⟨fun h => Finset.disjoint_left.mp hT_disj (hsT _ h) (H.branch_mem_verts i), hsnd⟩,
      rfl, by rw [List.getLast?_cons_of_ne_nil hne, hsl]⟩
    cases hs : s with
    | nil => exact absurd hs hne
    | cons a rest =>
      rw [hs] at hsh hsc; simp only [List.head?_cons, Option.some.injEq] at hsh; subst a
      exact List.isChain_cons_cons.mpr ⟨hti.symm, hsc⟩
  by_cases hyx : y = x
  · -- Case 1: y = x ⇒ K5!
    subst hyx
    apply hNoK; left
    let R : Fin 4 → List (Fin n) := ![H.φ 0 :: r0, H.φ 1 :: r1, H.φ 2 :: r2, H.φ 3 :: q3]
    have hq3_ne_x : ∀ w ∈ q3.dropLast, w ≠ y := fun w hw hEq =>
      hq3_disj w hw (hEq ▸ hyU3)
    have hR : ∀ i : Fin 4, (R i).IsChain G.Adj ∧ (R i).Nodup ∧
        (R i).head? = some (H.φ i) ∧ (R i).getLast? = some y ∧
        ∀ w ∈ (R i).tail.dropLast, w ∈ T ∧ w ≠ y := by
      intro i; fin_cases i
      · obtain ⟨h1, h2, h3, h4⟩ := cons_branch 0 t0 r0 y ht0 hr0_ch hr0_nd hr0_T hr0_h hr0_l
        exact ⟨h1, h2, h3, h4, fun w hw => ⟨hr0_T w (List.mem_of_mem_dropLast hw), (hr0_ne_x w hw).1⟩⟩
      · obtain ⟨h1, h2, h3, h4⟩ := cons_branch 1 t1 r1 y ht1 hr1_ch hr1_nd hr1_T hr1_h hr1_l
        exact ⟨h1, h2, h3, h4, fun w hw => ⟨hr1_T w (List.mem_of_mem_dropLast hw), (hr1_ne_x w hw).1⟩⟩
      · obtain ⟨h1, h2, h3, h4⟩ := cons_branch 2 t2 r2 y ht2 hq2_ch hq2_nd hr2_T hq2_h hq2_l
        exact ⟨h1, h2, h3, h4, fun w hw => ⟨hr2_T w (List.mem_of_mem_dropLast hw), (hr2_ne_x w hw).1⟩⟩
      · obtain ⟨h1, h2, h3, h4⟩ := cons_branch 3 t3 q3 y ht3 hq3_ch hq3_nd hq3_T hq3_h hq3_l
        exact ⟨h1, h2, h3, h4, fun w hw => ⟨hq3_T w (List.mem_of_mem_dropLast hw), hq3_ne_x w hw⟩⟩
    have hdisj01 : Disjoint r0.dropLast.toFinset r1.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
      obtain ⟨_, m1, hm1lt, hm1, rfl⟩ := hr0_ne_x w h1
      obtain ⟨_, m2, hm2gt, hm2, hEq⟩ := hr1_ne_x _ h2
      have := hp01_inj m2 m1 hm2 hm1 hEq; omega
    have hdisj02 : Disjoint r0.dropLast.toFinset r2.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
      obtain ⟨_, m1, _, hm1, rfl⟩ := hr0_ne_x w h1
      exact (hr2_ne_x _ h2).2 (List.mem_toFinset.mpr (List.getElem_mem hm1))
    have hdisj12 : Disjoint r1.dropLast.toFinset r2.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
      obtain ⟨_, m1, _, hm1, rfl⟩ := hr1_ne_x w h1
      exact (hr2_ne_x _ h2).2 (List.mem_toFinset.mpr (List.getElem_mem hm1))
    have hdisj_q3 : ∀ s : List (Fin n), s.toFinset ⊆ U3 → Disjoint s.dropLast.toFinset q3.dropLast.toFinset := by
      intro s hs; rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
      exact hq3_disj w h2 (hs (List.mem_toFinset.mpr (List.mem_of_mem_dropLast h1)))
    have hR_disj : ∀ i j : Fin 4, i ≠ j →
        Disjoint (R i).tail.dropLast.toFinset (R j).tail.dropLast.toFinset := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | dsimp [R]
      · exact hdisj01
      · exact hdisj02
      · exact hdisj_q3 r0 (Finset.subset_union_left.trans Finset.subset_union_left)
      · exact hdisj01.symm
      · exact hdisj12
      · exact hdisj_q3 r1 (Finset.subset_union_right.trans Finset.subset_union_left)
      · exact hdisj02.symm
      · exact hdisj12.symm
      · exact hdisj_q3 r2 Finset.subset_union_right
      · exact (hdisj_q3 r0 (Finset.subset_union_left.trans Finset.subset_union_left)).symm
      · exact (hdisj_q3 r1 (Finset.subset_union_right.trans Finset.subset_union_left)).symm
      · exact (hdisj_q3 r2 Finset.subset_union_right).symm
    exact H.k5_of_star4 T hT_disj y hyT R hR hR_disj
  · -- Case 2: y ≠ x ⇒ y lies in r0.dropLast, r1.dropLast, or r2.dropLast ⇒ K3,3 via k33_of_branch_split!
    apply hNoK; right
    -- Helper: given branch permutation (a, b, c) of {0, 1, 2} with tree paths (sa, sb, sc) to x
    -- and y ∈ sc.dropLast, split sc at y to build K33!
    have split_branch : ∀ (a b c : Fin 4)
        (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha3 : a ≠ 3) (hb3 : b ≠ 3) (hc3 : c ≠ 3)
        (ta tb tc : Fin n) (hta : G.Adj ta (H.φ a)) (htb : G.Adj tb (H.φ b)) (htc : G.Adj tc (H.φ c))
        (sa sb sc : List (Fin n))
        (hsa_c : sa.IsChain G.Adj) (hsa_nd : sa.Nodup) (hsa_T : ∀ w ∈ sa, w ∈ T) (hsa_h : sa.head? = some ta) (hsa_l : sa.getLast? = some x)
        (hsb_c : sb.IsChain G.Adj) (hsb_nd : sb.Nodup) (hsb_T : ∀ w ∈ sb, w ∈ T) (hsb_h : sb.head? = some tb) (hsb_l : sb.getLast? = some x)
        (hsc_c : sc.IsChain G.Adj) (hsc_nd : sc.Nodup) (hsc_T : ∀ w ∈ sc, w ∈ T) (hsc_h : sc.head? = some tc) (hsc_l : sc.getLast? = some x)
        (hsa_sub : sa.toFinset ⊆ U3) (hsb_sub : sb.toFinset ⊆ U3) (hsc_sub : sc.toFinset ⊆ U3)
        (hd_ab : Disjoint sa.dropLast.toFinset sb.dropLast.toFinset)
        (hd_ac : Disjoint sa.dropLast.toFinset sc.dropLast.toFinset)
        (hd_bc : Disjoint sb.dropLast.toFinset sc.dropLast.toFinset)
        (hy_sc : y ∈ sc.dropLast),
        IsSubdiv K33 G := by
      intro a b c hab hac hbc ha3 hb3 hc3 ta tb tc hta htb htc sa sb sc
        hsa_c hsa_nd hsa_T hsa_h hsa_l hsb_c hsb_nd hsb_T hsb_h hsb_l hsc_c hsc_nd hsc_T hsc_h hsc_l
        hsa_sub hsb_sub hsc_sub hd_ab hd_ac hd_bc hy_sc
      have hy_in_sc : y ∈ sc := List.mem_of_mem_dropLast hy_sc
      obtain ⟨iy, hiy, hiy_eq⟩ := List.getElem_of_mem hy_in_sc
      have hsc_ne : sc ≠ [] := by intro h; rw [h] at hiy; simp at hiy
      have hsc_inj : ∀ i j (hi : i < sc.length) (hj : j < sc.length), sc[i]'hi = sc[j]'hj → i = j :=
        fun i j hi hj h => congr_arg Fin.val ((List.nodup_iff_injective_getElem.mp hsc_nd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
      have hsc_last : sc[sc.length - 1]'(by omega) = x := by
        have : sc.getLast? = some (sc[sc.length - 1]'(by omega)) := by
          rw [List.getLast?_eq_some_getLast hsc_ne, List.getLast_eq_getElem]
        rw [hsc_l] at this; exact Option.some.inj this.symm
      have hsc_0 : sc[0]'(by omega) = tc := by
        have : sc.head? = some (sc[0]'(by omega)) := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        rw [hsc_h] at this; exact Option.some.inj this.symm
      have hiy_lt : iy < sc.length - 1 := by
        by_contra h1; have heq : iy = sc.length - 1 := by omega
        have : sc[iy]'hiy = sc[sc.length - 1]'(by omega) := by congr 1
        exact hyx (hiy_eq.symm.trans (this.trans hsc_last))
      let sc1 := listSlice sc 0 iy -- tc -> y
      let sc2 := (listSlice sc iy (sc.length - 1)).reverse -- x -> y
      let q_xa := (H.φ a :: sa).reverse
      let q_xb := (H.φ b :: sb).reverse
      let q_xy := sc2
      let q_cy := H.φ c :: sc1
      let q_dy := H.φ 3 :: q3
      obtain ⟨ha1, ha2, ha3', ha4⟩ := cons_branch a ta sa x hta hsa_c hsa_nd hsa_T hsa_h hsa_l
      obtain ⟨hb1, hb2, hb3', hb4⟩ := cons_branch b tb sb x htb hsb_c hsb_nd hsb_T hsb_h hsb_l
      have hsc1_h : sc1.head? = some tc := by rw [listSlice_head? sc (Nat.zero_le iy) hiy, hsc_0]
      have hsc1_l : sc1.getLast? = some y := by rw [listSlice_getLast? sc (Nat.zero_le iy) hiy, hiy_eq]
      have hsc1_T : ∀ w ∈ sc1, w ∈ T := fun w hw => by
        obtain ⟨m, _, _, hm, rfl⟩ := (listSlice_mem_iff sc (Nat.zero_le iy) hiy w).mp hw
        exact hsc_T _ (List.getElem_mem hm)
      obtain ⟨hc1, hc2, hc3', hc4⟩ := cons_branch c tc sc1 y htc (listSlice_isChain hsc_c 0 iy)
        (listSlice_nodup hsc_nd 0 iy) hsc1_T hsc1_h hsc1_l
      obtain ⟨hd1, hd2, hd3, hd4⟩ := cons_branch 3 t3 q3 y ht3 hq3_ch hq3_nd hq3_T hq3_h hq3_l
      have hsc2_h : sc2.head? = some x := by
        rw [head?_reverse_eq_getLast?, listSlice_getLast? sc (by omega) (by omega), hsc_last]
      have hsc2_l : sc2.getLast? = some y := by
        rw [getLast?_reverse_eq_head?, listSlice_head? sc (by omega) (by omega), hiy_eq]
      have h_xa : q_xa.IsChain G.Adj ∧ q_xa.Nodup ∧ q_xa.head? = some x ∧ q_xa.getLast? = some (H.φ a) :=
        ⟨chain_reverse (fun h => h.symm) ha1, List.nodup_reverse.mpr ha2,
         by rw [head?_reverse_eq_getLast?, ha4], by rw [getLast?_reverse_eq_head?, ha3']⟩
      have h_xb : q_xb.IsChain G.Adj ∧ q_xb.Nodup ∧ q_xb.head? = some x ∧ q_xb.getLast? = some (H.φ b) :=
        ⟨chain_reverse (fun h => h.symm) hb1, List.nodup_reverse.mpr hb2,
         by rw [head?_reverse_eq_getLast?, hb4], by rw [getLast?_reverse_eq_head?, hb3']⟩
      have h_xy : q_xy.IsChain G.Adj ∧ q_xy.Nodup ∧ q_xy.head? = some x ∧ q_xy.getLast? = some y :=
        ⟨chain_reverse (fun h => h.symm) (listSlice_isChain hsc_c iy (sc.length - 1)),
         List.nodup_reverse.mpr (listSlice_nodup hsc_nd iy (sc.length - 1)), hsc2_h, hsc2_l⟩
      -- Characterize interiors of all 5 paths:
      have hm_xa : ∀ w ∈ q_xa.tail.dropLast, w ∈ sa.dropLast := fun w hw => by
        dsimp only [q_xa] at hw; rw [tail_dropLast_reverse, List.mem_reverse] at hw; exact hw
      have hm_xb : ∀ w ∈ q_xb.tail.dropLast, w ∈ sb.dropLast := fun w hw => by
        dsimp only [q_xb] at hw; rw [tail_dropLast_reverse, List.mem_reverse] at hw; exact hw
      have hm_xy : ∀ w ∈ q_xy.tail.dropLast, ∃ m, iy < m ∧ m < sc.length - 1 ∧ ∃ hm : m < sc.length, sc[m]'hm = w := by
        intro w hw; dsimp only [q_xy, sc2] at hw; rw [tail_dropLast_reverse, List.mem_reverse] at hw
        obtain ⟨m, h1, h2, hm, rfl⟩ := (listSlice_mem_tail_dropLast_iff hsc_nd (by omega) (by omega) w).mp hw
        exact ⟨m, h1, h2, hm, rfl⟩
      have hm_cy : ∀ w ∈ q_cy.tail.dropLast, ∃ m, m < iy ∧ ∃ hm : m < sc.length, sc[m]'hm = w := by
        intro w hw; dsimp only [q_cy] at hw; simp only [List.tail_cons] at hw
        have hne1 : sc1 ≠ [] := by intro h; rw [h] at hsc1_l; simp at hsc1_l
        have hlast1 : sc1.getLast hne1 = y := by rw [List.getLast?_eq_some_getLast hne1] at hsc1_l; exact Option.some.inj hsc1_l
        have hsp := List.dropLast_append_getLast hne1; rw [hlast1] at hsp
        have hnd1 : sc1.Nodup := listSlice_nodup hsc_nd 0 iy; rw [← hsp, List.nodup_append] at hnd1
        have hny : w ≠ y := fun h => hnd1.2.2 _ hw _ (List.mem_singleton_self _) h
        obtain ⟨m, _, hm_le, hm, rfl⟩ := (listSlice_mem_iff sc (Nat.zero_le iy) hiy w).mp (List.mem_of_mem_dropLast hw)
        have hne_iy : m ≠ iy := fun h => hny (by subst h; exact hiy_eq)
        exact ⟨m, by omega, hm, rfl⟩
      have hm_sc_dl : ∀ m (hm : m < sc.length), m < sc.length - 1 → sc[m]'hm ∈ sc.dropLast := by
        intro m hm hlt
        have hsp := List.dropLast_append_getLast hsc_ne
        have hmem : sc[m]'hm ∈ sc.dropLast ++ [sc.getLast hsc_ne] := hsp.symm ▸ List.getElem_mem hm
        rw [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | hEq
        · exact h1
        · exfalso
          have hlast_eq : sc.getLast hsc_ne = sc[sc.length - 1]'(by omega) := List.getLast_eq_getElem hsc_ne
          rw [hlast_eq] at hEq
          have := hsc_inj m (sc.length - 1) hm (by omega) hEq; omega
      have hne_end_dl : ∀ (s : List (Fin n)), s.Nodup → s.getLast? = some x → ∀ w ∈ s.dropLast, w ≠ x := by
        intro s hsnd hsl w hw hEq
        have hne : s ≠ [] := by intro h; rw [h] at hsl; simp at hsl
        have hlast : s.getLast hne = x := by rw [List.getLast?_eq_some_getLast hne] at hsl; exact Option.some.inj hsl
        have hsp := List.dropLast_append_getLast hne; rw [hlast] at hsp
        rw [← hsp, List.nodup_append] at hsnd
        exact hsnd.2.2 _ hw _ (List.mem_singleton_self _) hEq
      have hmidT : ∀ q ∈ ([q_xa, q_xb, q_xy, q_cy, q_dy] : List (List (Fin n))),
          ∀ w ∈ q.tail.dropLast, w ∈ T ∧ w ≠ x ∧ w ≠ y := by
        intro q hq w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · have h1 := hm_xa w hw
          exact ⟨hsa_T w (List.mem_of_mem_dropLast h1), hne_end_dl sa hsa_nd hsa_l w h1,
            fun hEq => Finset.disjoint_left.mp hd_ac (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr (hEq ▸ hy_sc))⟩
        · have h1 := hm_xb w hw
          exact ⟨hsb_T w (List.mem_of_mem_dropLast h1), hne_end_dl sb hsb_nd hsb_l w h1,
            fun hEq => Finset.disjoint_left.mp hd_bc (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr (hEq ▸ hy_sc))⟩
        · obtain ⟨m, h1, h2, hm, rfl⟩ := hm_xy w hw
          exact ⟨hsc_T _ (List.getElem_mem hm),
            fun hEq => by have := hsc_inj m (sc.length - 1) hm (by omega) (hEq.trans hsc_last.symm); omega,
            fun hEq => by have := hsc_inj m iy hm hiy (hEq.trans hiy_eq.symm); omega⟩
        · obtain ⟨m, h1, hm, rfl⟩ := hm_cy w hw
          exact ⟨hsc_T _ (List.getElem_mem hm),
            fun hEq => by have := hsc_inj m (sc.length - 1) hm (by omega) (hEq.trans hsc_last.symm); omega,
            fun hEq => by have := hsc_inj m iy hm hiy (hEq.trans hiy_eq.symm); omega⟩
        · dsimp only [q_dy] at hw; simp only [List.tail_cons] at hw
          exact ⟨hq3_T w (List.mem_of_mem_dropLast hw),
            fun hEq => hq3_disj w hw (hEq ▸ hsa_sub (List.mem_toFinset.mpr (List.mem_of_getLast? hsa_l))),
            fun hEq => hq3_disj w hw (hEq ▸ hyU3)⟩
      have hdisj_q3_sub : ∀ s : List (Fin n), (∀ w ∈ s.tail.dropLast, w ∈ U3) →
          Disjoint s.tail.dropLast.toFinset q_dy.tail.dropLast.toFinset := by
        intro s hs; rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
        exact hq3_disj w h2 (hs w h1)
      have hdisj5 : ([q_xa, q_xb, q_xy, q_cy, q_dy] : List (List (Fin n))).Pairwise
          (fun p q => Disjoint p.tail.dropLast.toFinset q.tail.dropLast.toFinset) := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
        · rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
          exact Finset.disjoint_left.mp hd_ab (List.mem_toFinset.mpr (hm_xa w h1)) (List.mem_toFinset.mpr (hm_xb w h2))
        · rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
          obtain ⟨m, _, h2', hm, rfl⟩ := hm_xy w h2
          exact Finset.disjoint_left.mp hd_ac (List.mem_toFinset.mpr (hm_xa _ h1)) (List.mem_toFinset.mpr (hm_sc_dl m hm h2'))
        · rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
          obtain ⟨m, h2', hm, rfl⟩ := hm_cy w h2
          exact Finset.disjoint_left.mp hd_ac (List.mem_toFinset.mpr (hm_xa _ h1)) (List.mem_toFinset.mpr (hm_sc_dl m hm (by omega)))
        · exact hdisj_q3_sub q_xa (fun w hw => hsa_sub (List.mem_toFinset.mpr (List.mem_of_mem_dropLast (hm_xa w hw))))
        · rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
          obtain ⟨m, _, h2', hm, rfl⟩ := hm_xy w h2
          exact Finset.disjoint_left.mp hd_bc (List.mem_toFinset.mpr (hm_xb _ h1)) (List.mem_toFinset.mpr (hm_sc_dl m hm h2'))
        · rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
          obtain ⟨m, h2', hm, rfl⟩ := hm_cy w h2
          exact Finset.disjoint_left.mp hd_bc (List.mem_toFinset.mpr (hm_xb _ h1)) (List.mem_toFinset.mpr (hm_sc_dl m hm (by omega)))
        · exact hdisj_q3_sub q_xb (fun w hw => hsb_sub (List.mem_toFinset.mpr (List.mem_of_mem_dropLast (hm_xb w hw))))
        · rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
          obtain ⟨m1, h1a, _, hm1, rfl⟩ := hm_xy w h1
          obtain ⟨m2, h2b, hm2, hEq⟩ := hm_cy _ h2
          have := hsc_inj m2 m1 hm2 hm1 hEq; omega
        · exact hdisj_q3_sub q_xy (fun w hw => by
            obtain ⟨m, _, _, hm, rfl⟩ := hm_xy w hw; exact hsc_sub (List.mem_toFinset.mpr (List.getElem_mem hm)))
        · exact ⟨hdisj_q3_sub q_cy (fun w hw => by
            obtain ⟨m, _, hm, rfl⟩ := hm_cy w hw; exact hsc_sub (List.mem_toFinset.mpr (List.getElem_mem hm))), by simp⟩
      exact H.k33_of_branch_split T hT_disj a b c 3 hab hac ha3 hbc hb3 hc3 x y hxT hyT (Ne.symm hyx)
        q_xa q_xb q_xy q_cy q_dy h_xa h_xb h_xy ⟨hc1, hc2, hc3', hc4⟩ ⟨hd1, hd2, hd3, hd4⟩ hmidT hdisj5
    have hdisj01 : Disjoint r0.dropLast.toFinset r1.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
      obtain ⟨_, m1, hm1lt, hm1, rfl⟩ := hr0_ne_x w h1
      obtain ⟨_, m2, hm2gt, hm2, hEq⟩ := hr1_ne_x _ h2
      have := hp01_inj m2 m1 hm2 hm1 hEq; omega
    have hdisj02 : Disjoint r0.dropLast.toFinset r2.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
      obtain ⟨_, m1, _, hm1, rfl⟩ := hr0_ne_x w h1
      exact (hr2_ne_x _ h2).2 (List.mem_toFinset.mpr (List.getElem_mem hm1))
    have hdisj12 : Disjoint r1.dropLast.toFinset r2.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
      obtain ⟨_, m1, _, hm1, rfl⟩ := hr1_ne_x w h1
      exact (hr2_ne_x _ h2).2 (List.mem_toFinset.mpr (List.getElem_mem hm1))
    have mem_dl_of_ne_x : ∀ (s : List (Fin n)), s.getLast? = some x → y ∈ s → y ∈ s.dropLast := by
      intro s hsl hys
      have hne : s ≠ [] := by intro h; rw [h] at hsl; simp at hsl
      have hlast : s.getLast hne = x := by rw [List.getLast?_eq_some_getLast hne] at hsl; exact Option.some.inj hsl
      have hsp := List.dropLast_append_getLast hne; rw [hlast] at hsp
      rw [← hsp, List.mem_append, List.mem_singleton] at hys
      rcases hys with h1 | h2
      · exact h1
      · exact absurd h2 hyx
    have hr0_U : r0.toFinset ⊆ U3 := Finset.subset_union_left.trans Finset.subset_union_left
    have hr1_U : r1.toFinset ⊆ U3 := Finset.subset_union_right.trans Finset.subset_union_left
    have hr2_U : r2.toFinset ⊆ U3 := Finset.subset_union_right
    rcases Finset.mem_union.mp hyU3 with hy01 | hy2
    · rcases Finset.mem_union.mp hy01 with hy0 | hy1
      · exact split_branch 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          t1 t2 t0 ht1 ht2 ht0 r1 r2 r0 hr1_ch hr1_nd hr1_T hr1_h hr1_l hq2_ch hq2_nd hr2_T hq2_h hq2_l
          hr0_ch hr0_nd hr0_T hr0_h hr0_l hr1_U hr2_U hr0_U hdisj12 hdisj01.symm hdisj02.symm
          (mem_dl_of_ne_x r0 hr0_l (List.mem_toFinset.mp hy0))
      · exact split_branch 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          t0 t2 t1 ht0 ht2 ht1 r0 r2 r1 hr0_ch hr0_nd hr0_T hr0_h hr0_l hq2_ch hq2_nd hr2_T hq2_h hq2_l
          hr1_ch hr1_nd hr1_T hr1_h hr1_l hr0_U hr2_U hr1_U hdisj02 hdisj01 hdisj12.symm
          (mem_dl_of_ne_x r1 hr1_l (List.mem_toFinset.mp hy1))
    · exact split_branch 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        t0 t1 t2 ht0 ht1 ht2 r0 r1 r2 hr0_ch hr0_nd hr0_T hr0_h hr0_l hr1_ch hr1_nd hr1_T hr1_h hr1_l
        hq2_ch hq2_nd hr2_T hq2_h hq2_l hr0_U hr1_U hr2_U hdisj01 hdisj02 hdisj12
        (mem_dl_of_ne_x r2 hq2_l (List.mem_toFinset.mp hy2))

/-- Classify every component `T = H.comp r hr`: either `Att(T) = {φ a, φ b, φ c}` (T3) or
`Att(T) = {x ∈ H.int a b, φ c, φ d}` (T4). -/
lemma K4Data.comp_classify {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (hNo2 : NoTwoDisjointCycles G) (hNoK : ¬ HasKuratowski G)
    (hAvoid : ∀ S : Finset (Fin n), S.card ≤ 2 → HasCycleAvoid G S)
    (hmin : ∀ v : Fin n, 3 ≤ (G.neighborFinset v).card)
    (r : Fin n) (hr : r ∈ Finset.univ \ H.verts) :
    (∃ a b c : Fin 4, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ H.att r hr = {H.φ a, H.φ b, H.φ c}) ∨
    (∃ a b c d : Fin 4, ∃ (hab : a ≠ b), c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
      ∃ x ∈ H.int a b hab, H.att r hr = {x, H.φ c, H.φ d}) := by
  have hge3 := H.comp_att_card_ge_three hNo2 hAvoid hmin r hr
  have hnot4 := H.comp_not_all_four_branch hNoK r hr
  -- First, Att cannot contain TWO distinct internal vertices:
  have h_at_most_one_int : ∀ u ∈ H.att r hr, ∀ v ∈ H.att r hr, u ≠ v →
      (∃ i j : Fin 4, ∃ hij : i ≠ j, u ∈ H.int i j hij) →
      (∃ a b : Fin 4, ∃ hab : a ≠ b, v ∈ H.int a b hab) → False := by
    intro u hu v hv huv ⟨i, j, hij, huI⟩ ⟨a, b, hab, hvI⟩
    obtain ⟨Q, hQ, hQ3, _⟩ := H.comp_hAvoidPath r hr hu hv huv
    by_cases hsame : k4Edge i j hij = k4Edge a b hab
    · rw [H.int_eq_edge, ← hsame, ← H.int_eq_edge] at hvI
      exact no_hAvoid_same_path H hNo2 i j hij
        ((H.mem_path_iff i j hij u).mpr (Or.inr (Or.inr huI)))
        ((H.mem_path_iff i j hij v).mpr (Or.inr (Or.inr hvI)))
        huv (Or.inl huI) hQ (Or.inl hQ3)
    · -- Either {i,j} and {a,b} share a vertex (adj_int) or are disjoint (opp_int)!
      by_cases hia : i = a
      · subst hia
        have hjb : j ≠ b := fun h => hsame (by subst h; rfl)
        exact no_hAvoid_adj_int H hNo2 i j b hij hjb hab huI hvI hQ
      · by_cases hib : i = b
        · subst hib
          have hja : j ≠ a := fun h => hsame (by subst h; exact (k4Edge_symm i j hij).symm)
          have hvI' : v ∈ H.int i a hab.symm := by rw [H.int_symm]; exact hvI
          exact no_hAvoid_adj_int H hNo2 i j a hij hja hab.symm huI hvI' hQ
        · by_cases hja : j = a
          · subst hja
            have hib' : i ≠ b := hib
            have huI' : u ∈ H.int j i hij.symm := by rw [H.int_symm]; exact huI
            exact no_hAvoid_adj_int H hNo2 j i b hij.symm hib' hab huI' hvI hQ
          · by_cases hjb : j = b
            · subst hjb
              have huI' : u ∈ H.int j i hij.symm := by rw [H.int_symm]; exact huI
              have hvI' : v ∈ H.int j a hab.symm := by rw [H.int_symm]; exact hvI
              exact no_hAvoid_adj_int H hNo2 j i a hij.symm hia hab.symm huI' hvI' hQ
            · exact no_hAvoid_opp_int H hNoK i j a b hij hia hib hja hjb hab huI hvI hQ
  -- Second, if x ∈ H.int a b is in Att, then neither φ a nor φ b can be in Att:
  have h_int_not_end : ∀ (a b : Fin 4) (hab : a ≠ b) (x : Fin n),
      x ∈ H.int a b hab → x ∈ H.att r hr → H.φ a ∉ H.att r hr ∧ H.φ b ∉ H.att r hr := by
    intro a b hab x hxI hxA
    constructor
    · intro haA
      obtain ⟨Q, hQ, hQ3, _⟩ := H.comp_hAvoidPath r hr hxA haA (H.int_disj_branch a b hab hxI a)
      exact no_hAvoid_same_path H hNo2 a b hab
        ((H.mem_path_iff a b hab x).mpr (Or.inr (Or.inr hxI)))
        ((H.mem_path_iff a b hab _).mpr (Or.inl rfl))
        (H.int_disj_branch a b hab hxI a) (Or.inl hxI) hQ (Or.inl hQ3)
    · intro hbA
      obtain ⟨Q, hQ, hQ3, _⟩ := H.comp_hAvoidPath r hr hxA hbA (H.int_disj_branch a b hab hxI b)
      exact no_hAvoid_same_path H hNo2 a b hab
        ((H.mem_path_iff a b hab x).mpr (Or.inr (Or.inr hxI)))
        ((H.mem_path_iff a b hab _).mpr (Or.inr (Or.inl rfl)))
        (H.int_disj_branch a b hab hxI b) (Or.inl hxI) hQ (Or.inl hQ3)
  by_cases hex_int : ∃ x ∈ H.att r hr, ∃ a b : Fin 4, ∃ hab : a ≠ b, x ∈ H.int a b hab
  · right
    obtain ⟨x, hxA, a, b, hab, hxI⟩ := hex_int
    obtain ⟨c, d, hcd_lt, hca, hcb, hda, hdb, hall4⟩ := exists_other_two_fin4 a b hab
    obtain ⟨hna, hnb⟩ := h_int_not_end a b hab x hxI hxA
    have hsub : H.att r hr ⊆ {x, H.φ c, H.φ d} := by
      intro w hwA
      rcases H.mem_verts_cases (Finset.mem_filter.mp hwA).1 with ⟨t, rfl⟩ | ⟨u, v, huv, hwI⟩
      · rcases hall4 t with rfl | rfl | rfl | rfl
        · exact absurd hwA hna
        · exact absurd hwA hnb
        · simp
        · simp
      · by_cases hwx : w = x
        · simp [hwx]
        · exact absurd (h_at_most_one_int w hwA x hxA hwx ⟨u, v, huv, hwI⟩ ⟨a, b, hab, hxI⟩) id
    have hcard3 : ({x, H.φ c, H.φ d} : Finset (Fin n)).card ≤ 3 := by
      calc ({x, H.φ c, H.φ d} : Finset (Fin n)).card ≤ ({H.φ c, H.φ d} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := by gcongr; exact Finset.card_le_two
    have heq : H.att r hr = {x, H.φ c, H.φ d} := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨a, b, c, d, hab, hca, hcb, hda, hdb, hcd_lt.ne, x, hxI, heq⟩
  · left
    push Not at hex_int
    -- Every vertex of H.att r hr is a branch vertex H.φ i!
    push Not at hnot4
    obtain ⟨d, hd_not⟩ := hnot4
    have hex3 : ∃ a b c : Fin 4, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d ∧
        ∀ t : Fin 4, t = a ∨ t = b ∨ t = c ∨ t = d := by
      fin_cases d
      · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, fun t => by fin_cases t <;> decide⟩
      · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, fun t => by fin_cases t <;> decide⟩
      · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide, fun t => by fin_cases t <;> decide⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, fun t => by fin_cases t <;> decide⟩
    obtain ⟨a, b, c, hab, hbc, hac, had, hbd, hcd, hall4⟩ := hex3
    have hsub : H.att r hr ⊆ {H.φ a, H.φ b, H.φ c} := by
      intro w hwA
      rcases H.mem_verts_cases (Finset.mem_filter.mp hwA).1 with ⟨t, rfl⟩ | ⟨u, v, huv, hwI⟩
      · rcases hall4 t with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · exact absurd hwA hd_not
      · exact absurd hwI (hex_int w hwA u v huv)
    have hcard3 : ({H.φ a, H.φ b, H.φ c} : Finset (Fin n)).card ≤ 3 := by
      calc ({H.φ a, H.φ b, H.φ c} : Finset (Fin n)).card ≤ ({H.φ b, H.φ c} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := by gcongr; exact Finset.card_le_two
    have heq : H.att r hr = {H.φ a, H.φ b, H.φ c} := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨a, b, c, hab, hbc, hac, heq⟩

/-- An edge `G.Adj u v` inside `H.verts` is an edge of `H` if `(u, v)` or `(v, u)` occurs
consecutively on some `H.P e`. -/
def K4Data.IsHEdge {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G) (u v : Fin n) : Prop :=
  ∃ e : Edge K4, (u, v) ∈ (H.P e).zip (H.P e).tail ∨ (v, u) ∈ (H.P e).zip (H.P e).tail

/-- Every chord of `H` (edge in `H.verts` that is not an `H`-edge) is either T1 (`φ a ~ φ b`
with `3 ≤ (H.path a b).length`) or T2 (`x ∈ H.int a b` adjacent to `φ c`, `c ∉ {a, b}`). -/
lemma K4Data.chord_classify {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (hNo2 : NoTwoDisjointCycles G) (hNoK : ¬ HasKuratowski G)
    {u v : Fin n} (hu : u ∈ H.verts) (hv : v ∈ H.verts)
    (hadj : G.Adj u v) (hnotH : ¬ H.IsHEdge u v) :
    (∃ a b : Fin 4, ∃ hab : a ≠ b, u = H.φ a ∧ v = H.φ b ∧ 3 ≤ (H.path a b hab).length) ∨
    (∃ a b c : Fin 4, ∃ hab : a ≠ b, c ≠ a ∧ c ≠ b ∧
      ((u ∈ H.int a b hab ∧ v = H.φ c) ∨ (v ∈ H.int a b hab ∧ u = H.φ c))) := by
  have huv : u ≠ v := G.ne_of_adj hadj
  have hQ : HAvoidPath H u v [u, v] :=
    ⟨by simp [huv], by simp [List.isChain_cons_cons, hadj], rfl, rfl, fun w hw => by simp at hw⟩
  have hnot_zip_path : ∀ (a b : Fin 4) (hab : a ≠ b),
      (u, v) ∉ (H.path a b hab).zip (H.path a b hab).tail ∧
      (v, u) ∉ (H.path a b hab).zip (H.path a b hab).tail := by
    intro a b hab
    have hzip_rev : ∀ (l : List (Fin n)) (p q : Fin n),
        (p, q) ∈ l.reverse.zip l.reverse.tail → (q, p) ∈ l.zip l.tail := by
      intro l p q h
      obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem h
      have hlen_z : (l.reverse.zip l.reverse.tail).length = l.length - 1 := by
        simp [List.length_zip, List.length_reverse, List.length_tail]
      have hm_lt : m < l.length - 1 := by omega
      have h1 : (l.reverse.zip l.reverse.tail)[m]'hm =
          (l.reverse[m]'(by rw [List.length_reverse]; omega),
           l.reverse[m + 1]'(by rw [List.length_reverse]; omega)) := by
        simp only [List.getElem_zip, List.getElem_tail]
      rw [h1, List.getElem_reverse, List.getElem_reverse] at hmeq
      have hpq := Prod.mk.inj hmeq
      let idx := l.length - 2 - m
      have hlt2 : idx < (l.zip l.tail).length := by simp [idx, List.length_zip, List.length_tail]; omega
      have hget2 : (l.zip l.tail)[idx]'hlt2 = (q, p) := by
        simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq]
        constructor
        · rw [← hpq.2]; congr 1; omega
        · rw [← hpq.1]; congr 1; omega
      rw [← hget2]; exact List.getElem_mem hlt2
    unfold K4Data.path
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceDIte]
      exact ⟨fun h => hnotH ⟨⟨(a, b), hlt, hab⟩, Or.inl h⟩,
             fun h => hnotH ⟨⟨(a, b), hlt, hab⟩, Or.inr h⟩⟩
    · simp only [hlt, ↓reduceDIte]
      have hba : b < a := lt_of_le_of_ne (le_of_not_gt hlt) hab.symm
      exact ⟨fun h => hnotH ⟨⟨(b, a), hba, hab.symm⟩, Or.inr (hzip_rev _ u v h)⟩,
             fun h => hnotH ⟨⟨(b, a), hba, hab.symm⟩, Or.inl (hzip_rev _ v u h)⟩⟩
  rcases H.mem_verts_cases hu with ⟨a, rfl⟩ | ⟨a, b, hab, huI⟩
  · rcases H.mem_verts_cases hv with ⟨b, rfl⟩ | ⟨c, d, hcd, hvI⟩
    · left
      have hab : a ≠ b := fun h => huv (congr_arg H.φ h)
      refine ⟨a, b, hab, rfl, rfl, ?_⟩
      by_contra hlt3; push Not at hlt3
      have hlen2 : (H.path a b hab).length = 2 := by
        cases hp : H.path a b hab with
        | nil => have := H.path_head? a b hab; rw [hp] at this; simp at this
        | cons x t =>
          cases t with
          | nil =>
            have h1 := H.path_head? a b hab; have h2 := H.path_getLast? a b hab
            rw [hp] at h1 h2; simp at h1 h2; exact absurd (h1.symm.trans h2) huv
          | cons y r =>
            cases r with
            | nil => rfl
            | cons _ _ => rw [hp] at hlt3; simp at hlt3; omega
      cases hp : H.path a b hab with
      | nil => rw [hp] at hlen2; simp at hlen2
      | cons x t =>
        cases t with
        | nil => rw [hp] at hlen2; simp at hlen2
        | cons y r =>
          cases r with
          | cons _ _ => rw [hp] at hlen2; simp at hlen2
          | nil =>
            have h1 := H.path_head? a b hab; have h2 := H.path_getLast? a b hab
            rw [hp] at h1 h2; simp at h1 h2; subst x; subst y
            exact (hnot_zip_path a b hab).1 (by rw [hp]; simp)
    · right
      by_cases hac : a = c
      · subst hac
        exfalso
        exact no_hAvoid_same_path H hNo2 a d hcd
          ((H.mem_path_iff a d hcd _).mpr (Or.inl rfl))
          ((H.mem_path_iff a d hcd v).mpr (Or.inr (Or.inr hvI)))
          huv (Or.inr hvI) hQ (Or.inr (hnot_zip_path a d hcd))
      · by_cases had : a = d
        · subst had
          exfalso
          exact no_hAvoid_same_path H hNo2 c a hcd
            ((H.mem_path_iff c a hcd _).mpr (Or.inr (Or.inl rfl)))
            ((H.mem_path_iff c a hcd v).mpr (Or.inr (Or.inr hvI)))
            huv (Or.inr hvI) hQ (Or.inr (hnot_zip_path c a hcd))
        · exact ⟨c, d, a, hcd, hac, had, Or.inr ⟨hvI, rfl⟩⟩
  · rcases H.mem_verts_cases hv with ⟨c, rfl⟩ | ⟨c, d, hcd, hvI⟩
    · right
      by_cases hca : c = a
      · subst hca
        exfalso
        exact no_hAvoid_same_path H hNo2 c b hab
          ((H.mem_path_iff c b hab u).mpr (Or.inr (Or.inr huI)))
          ((H.mem_path_iff c b hab _).mpr (Or.inl rfl))
          huv (Or.inl huI) hQ (Or.inr (hnot_zip_path c b hab))
      · by_cases hcb : c = b
        · subst hcb
          exfalso
          exact no_hAvoid_same_path H hNo2 a c hab
            ((H.mem_path_iff a c hab u).mpr (Or.inr (Or.inr huI)))
            ((H.mem_path_iff a c hab _).mpr (Or.inr (Or.inl rfl)))
            huv (Or.inl huI) hQ (Or.inr (hnot_zip_path a c hab))
        · exact ⟨a, b, c, hab, hca, hcb, Or.inl ⟨huI, rfl⟩⟩
    · exfalso
      by_cases hsame : k4Edge a b hab = k4Edge c d hcd
      · rw [H.int_eq_edge, ← hsame, ← H.int_eq_edge] at hvI
        exact no_hAvoid_same_path H hNo2 a b hab
          ((H.mem_path_iff a b hab u).mpr (Or.inr (Or.inr huI)))
          ((H.mem_path_iff a b hab v).mpr (Or.inr (Or.inr hvI)))
          huv (Or.inl huI) hQ (Or.inr (hnot_zip_path a b hab))
      · by_cases hac : a = c
        · subst hac
          exact no_hAvoid_adj_int H hNo2 a b d hab (fun h => hsame (by subst h; rfl)) hcd huI hvI hQ
        · by_cases had : a = d
          · subst had
            have hvI' : v ∈ H.int a c hcd.symm := by rw [H.int_symm]; exact hvI
            exact no_hAvoid_adj_int H hNo2 a b c hab (fun h => hsame (by subst h; exact (k4Edge_symm a b hab).symm)) hcd.symm huI hvI' hQ
          · by_cases hbc : b = c
            · subst hbc
              have huI' : u ∈ H.int b a hab.symm := by rw [H.int_symm]; exact huI
              exact no_hAvoid_adj_int H hNo2 b a d hab.symm had hcd huI' hvI hQ
            · by_cases hbd : b = d
              · subst hbd
                have huI' : u ∈ H.int b a hab.symm := by rw [H.int_symm]; exact huI
                have hvI' : v ∈ H.int b c hcd.symm := by rw [H.int_symm]; exact hvI
                exact no_hAvoid_adj_int H hNo2 b a c hab.symm hac hcd.symm huI' hvI' hQ
              · exact no_hAvoid_opp_int H hNoK a b c d hab hac had hbc hbd hcd huI hvI hQ

/-! ### Part 4F: Footprints, Bridge Predicates, Acyclicity After Deleting a Pair -/

noncomputable def K4Data.footprint {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (Bset : Finset (Fin 4)) (Iset : Finset (Edge K4)) (Out : Finset (Fin n)) : Finset (Fin n) :=
  (Bset.image H.φ) ∪ (Iset.biUnion fun e => (H.P e).tail.dropLast.toFinset) ∪ Out

lemma K4Data.no_disjoint_footprints {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (hNo2 : NoTwoDisjointCycles G)
    {B1 B2 : Finset (Fin 4)} {I1 I2 : Finset (Edge K4)} {O1 O2 : Finset (Fin n)}
    (hO1 : Disjoint O1 H.verts) (hO2 : Disjoint O2 H.verts)
    (hB : Disjoint B1 B2) (hI : Disjoint I1 I2) (hO : Disjoint O1 O2)
    (hc1 : ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ ∀ v ∈ c.support, v ∈ H.footprint B1 I1 O1)
    (hc2 : ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ ∀ v ∈ c.support, v ∈ H.footprint B2 I2 O2) :
    False := by
  obtain ⟨u1, c1, hc1', hsub1⟩ := hc1
  obtain ⟨u2, c2, hc2', hsub2⟩ := hc2
  obtain ⟨w, hw1, hw2⟩ := hNo2 u1 u2 c1 c2 hc1' hc2'
  have hf1 := hsub1 w hw1
  have hf2 := hsub2 w hw2
  simp only [K4Data.footprint, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hf1 hf2
  have hmem_I_verts : ∀ (e : Edge K4), w ∈ (H.P e).tail.dropLast.toFinset → w ∈ H.verts := fun e he =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, he⟩)
  rcases hf1 with (⟨i1, hi1, rfl⟩ | ⟨e1, he1, hwe1⟩) | hwO1
  · rcases hf2 with (⟨i2, hi2, hEq⟩ | ⟨e2, _, hwe2⟩) | hwO2
    · exact Finset.disjoint_left.mp hB hi1 (H.φ.injective hEq ▸ hi2)
    · exact H.mid_branch e2 _ (List.mem_toFinset.mp hwe2) ⟨i1, rfl⟩
    · exact Finset.disjoint_left.mp hO2 hwO2 (H.branch_mem_verts i1)
  · rcases hf2 with (⟨i2, _, hEq⟩ | ⟨e2, he2, hwe2⟩) | hwO2
    · exact H.mid_branch e1 _ (List.mem_toFinset.mp hwe1) ⟨i2, hEq⟩
    · by_cases he12 : e1 = e2
      · subst he12; exact Finset.disjoint_left.mp hI he1 he2
      · exact Finset.disjoint_left.mp (H.mid_disj e1 e2 he12) hwe1 hwe2
    · exact Finset.disjoint_left.mp hO2 hwO2 (hmem_I_verts e1 hwe1)
  · rcases hf2 with (⟨i2, _, rfl⟩ | ⟨e2, _, hwe2⟩) | hwO2
    · exact Finset.disjoint_left.mp hO1 hwO1 (H.branch_mem_verts i2)
    · exact Finset.disjoint_left.mp hO1 hwO1 (hmem_I_verts e2 hwe2)
    · exact Finset.disjoint_left.mp hO hwO1 hwO2

lemma K4Data.comp_eq_of_mem {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {r₁ r₂ : Fin n} (hr₁ : r₁ ∈ Finset.univ \ H.verts) (hr₂ : r₂ ∈ Finset.univ \ H.verts)
    {w : Fin n} (hw1 : w ∈ H.comp r₁ hr₁) (hw2 : w ∈ H.comp r₂ hr₂) :
    H.comp r₁ hr₁ = H.comp r₂ hr₂ := by
  simp only [K4Data.comp, compIn, Finset.mem_filter] at hw1 hw2
  obtain ⟨_, hwU, hr1w⟩ := hw1
  obtain ⟨_, _, hr2w⟩ := hw2
  have h12 : (G.induce ((Finset.univ \ H.verts : Finset (Fin n)) : Set (Fin n))).Reachable
      ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ := hr1w.trans hr2w.symm
  ext x
  simp only [K4Data.comp, compIn, Finset.mem_filter]
  exact ⟨fun ⟨hxU, _, h1x⟩ => ⟨hxU, hxU, h12.symm.trans h1x⟩,
         fun ⟨hxU, _, h2x⟩ => ⟨hxU, hxU, h12.trans h2x⟩⟩

lemma K4Data.comp_disjoint_of_att_ne {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {r₁ r₂ : Fin n} (hr₁ : r₁ ∈ Finset.univ \ H.verts) (hr₂ : r₂ ∈ Finset.univ \ H.verts)
    (hne : H.att r₁ hr₁ ≠ H.att r₂ hr₂) : Disjoint (H.comp r₁ hr₁) (H.comp r₂ hr₂) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have hcomp := H.comp_eq_of_mem hr₁ hr₂ hw1 hw2
  apply hne
  ext v; simp only [K4Data.att, Finset.mem_filter, hcomp]

-- Bridge predicates on H:
def K4Data.HasT1 {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G) (a b : Fin 4) : Prop :=
  ∃ hab : a ≠ b, G.Adj (H.φ a) (H.φ b) ∧ 3 ≤ (H.path a b hab).length

def K4Data.HasT2 {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G) (a b c : Fin 4) : Prop :=
  ∃ hab : a ≠ b, c ≠ a ∧ c ≠ b ∧ ∃ x ∈ H.int a b hab, G.Adj x (H.φ c)

def K4Data.HasT2m {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G) (a b c : Fin 4) : Prop :=
  ∃ hab : a ≠ b, c ≠ a ∧ c ≠ b ∧
    ∃ x₁ ∈ H.int a b hab, ∃ x₂ ∈ H.int a b hab, x₁ ≠ x₂ ∧ G.Adj x₁ (H.φ c) ∧ G.Adj x₂ (H.φ c)

def K4Data.HasT3 {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G) (a b c : Fin 4) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ∃ r, ∃ hr : r ∈ Finset.univ \ H.verts, H.att r hr = {H.φ a, H.φ b, H.φ c}

def K4Data.HasT4 {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G) (a b : Fin 4) : Prop :=
  ∃ hab : a ≠ b, ∃ c d : Fin 4, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
    ∃ r, ∃ hr : r ∈ Finset.univ \ H.verts, ∃ x ∈ H.int a b hab, H.att r hr = {x, H.φ c, H.φ d}

lemma K4Data.hasT1_symm {n : ℕ} {G : SimpleGraph (Fin n)} {H : K4Data G} {a b : Fin 4}
    (h : H.HasT1 a b) : H.HasT1 b a := by
  obtain ⟨hab, hadj, hlen⟩ := h
  exact ⟨hab.symm, hadj.symm, by rw [← H.path_reverse a b hab, List.length_reverse]; exact hlen⟩

lemma K4Data.hasT2_symm {n : ℕ} {G : SimpleGraph (Fin n)} {H : K4Data G} {a b c : Fin 4}
    (h : H.HasT2 a b c) : H.HasT2 b a c := by
  obtain ⟨hab, hca, hcb, x, hx, hadj⟩ := h
  exact ⟨hab.symm, hcb, hca, x, by rw [H.int_symm]; exact hx, hadj⟩

lemma K4Data.hasT2m_symm {n : ℕ} {G : SimpleGraph (Fin n)} {H : K4Data G} {a b c : Fin 4}
    (h : H.HasT2m a b c) : H.HasT2m b a c := by
  obtain ⟨hab, hca, hcb, x1, hx1, x2, hx2, h12, ha1, ha2⟩ := h
  exact ⟨hab.symm, hcb, hca, x1, by rw [H.int_symm]; exact hx1, x2, by rw [H.int_symm]; exact hx2, h12, ha1, ha2⟩

lemma K4Data.hasT4_symm {n : ℕ} {G : SimpleGraph (Fin n)} {H : K4Data G} {a b : Fin 4}
    (h : H.HasT4 a b) : H.HasT4 b a := by
  obtain ⟨hab, c, d, hca, hcb, hda, hdb, hcd, r, hr, x, hx, hatt⟩ := h
  exact ⟨hab.symm, c, d, hcb, hca, hdb, hda, hcd, r, hr, x, by rw [H.int_symm]; exact hx, hatt⟩

-- Footprint cycle builders:
lemma K4Data.cycle_of_link1_short {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {a b : Fin 4} (hab : a ≠ b) {Q : List (Fin n)} {Out : Finset (Fin n)}
    (hQ : HAvoidPath H (H.φ a) (H.φ b) Q) (hQout : ∀ w ∈ Q.tail.dropLast, w ∈ Out)
    (hlen : 3 ≤ (H.path a b hab).length ∨ 3 ≤ Q.length) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧
      ∀ v ∈ c.support, v ∈ H.footprint {a, b} {k4Edge a b hab} Out := by
  have hdisj : Disjoint (H.path a b hab).tail.dropLast.toFinset Q.tail.dropLast.toFinset := by
    rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
    exact hQ.2.2.2.2 w h2 (H.int_subset_verts a b hab (List.mem_toFinset.mpr h1))
  obtain ⟨c, hc, hmem⟩ := cycle_of_two_paths (H.path a b hab) Q (H.φ a) (H.φ b)
    (H.φ.injective.ne hab) (H.path_chain a b hab) (H.path_nodup a b hab)
    (H.path_head? a b hab) (H.path_getLast? a b hab)
    hQ.2.1 hQ.1 hQ.2.2.1 hQ.2.2.2.1 hdisj hlen
  refine ⟨H.φ a, c, hc, fun v hv => ?_⟩
  simp only [K4Data.footprint, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_insert, Finset.mem_singleton]
  rcases (hmem v).mp hv with hp | hq
  · rcases (H.mem_path_iff a b hab v).mp hp with rfl | rfl | hm
    · exact Or.inl (Or.inl ⟨a, Or.inl rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨b, Or.inr rfl, rfl⟩)
    · rw [H.int_eq_edge] at hm
      exact Or.inl (Or.inr ⟨k4Edge a b hab, rfl, hm⟩)
  · rcases mem_list_eq_head_or_last_or_mid hQ.2.2.1 hQ.2.2.2.1 hq with rfl | rfl | hm
    · exact Or.inl (Or.inl ⟨a, Or.inl rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨b, Or.inr rfl, rfl⟩)
    · exact Or.inr (hQout v hm)

lemma K4Data.cycle_of_link1_tri {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {Q : List (Fin n)} {Out : Finset (Fin n)}
    (hQ : HAvoidPath H (H.φ a) (H.φ b) Q) (hQout : ∀ w ∈ Q.tail.dropLast, w ∈ Out) :
    ∃ u, ∃ cyc : G.Walk u u, cyc.IsCycle ∧
      ∀ v ∈ cyc.support, v ∈ H.footprint {a, b, c} {k4Edge a c hac, k4Edge b c hbc} Out := by
  set p := H.path a c hac
  set q := H.path c b hbc.symm
  have hp_drop_disj : ∀ x ∈ p.dropLast, x ∉ q := by
    intro x hx hxq
    have hx_ne : x ≠ H.φ c := by
      have hp_ne : p ≠ [] := by intro h; have h1 : p.head? = some (H.φ a) := H.path_head? a c hac; rw [h] at h1; simp at h1
      have hlast : p.getLast hp_ne = H.φ c := by
        have := H.path_getLast? a c hac; rw [List.getLast?_eq_some_getLast hp_ne] at this; exact Option.some.inj this
      have hsp := List.dropLast_append_getLast hp_ne; rw [hlast] at hsp
      have hnd : p.Nodup := H.path_nodup a c hac; rw [← hsp, List.nodup_append] at hnd
      exact fun hEq => hnd.2.2 _ hx _ (List.mem_singleton_self _) hEq
    have hxp := List.mem_of_mem_dropLast hx
    rw [H.mem_path_iff a c hac] at hxp; rw [H.mem_path_iff c b hbc.symm] at hxq
    rcases hxp with rfl | rfl | hm
    · rcases hxq with h1 | h2 | h3
      · exact hac (H.φ.injective h1)
      · exact hab (H.φ.injective h2)
      · exact H.int_disj_branch c b hbc.symm h3 a rfl
    · exact hx_ne rfl
    · rcases hxq with rfl | rfl | h3
      · exact H.int_disj_branch a c hac hm c rfl
      · exact H.int_disj_branch a c hac hm b rfl
      · exact Finset.disjoint_left.mp
          (H.int_disj hac hbc.symm (k4Edge_ne_of_not_mem hac hbc.symm (Or.inl ⟨hac, hab⟩))) hm h3
  obtain ⟨hrc, hrnd, hrh, hrl, hrmem⟩ := path_concat p q (H.φ a) (H.φ c) (H.φ b)
    (H.path_chain a c hac) (H.path_nodup a c hac) (H.path_head? a c hac) (H.path_getLast? a c hac)
    (H.path_chain c b hbc.symm) (H.path_nodup c b hbc.symm) (H.path_head? c b hbc.symm) (H.path_getLast? c b hbc.symm)
    hp_drop_disj
  set r := p.dropLast ++ q
  have hlen3 : 3 ≤ r.length := by
    have hsub : ({H.φ a, H.φ b, H.φ c} : Finset (Fin n)) ⊆ r.toFinset := by
      intro x hx; rw [List.mem_toFinset, hrmem]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl (List.mem_of_head? (H.path_head? a c hac))
      · exact Or.inr (List.mem_of_getLast? (H.path_getLast? c b hbc.symm))
      · exact Or.inr (List.mem_of_head? (H.path_head? c b hbc.symm))
    have h3 : ({H.φ a, H.φ b, H.φ c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [H.φ.injective.ne hab, H.φ.injective.ne hac]),
          Finset.card_insert_of_notMem (by simp [H.φ.injective.ne hbc]), Finset.card_singleton]
    have := Finset.card_le_card hsub; rw [List.toFinset_card_of_nodup hrnd, h3] at this; exact this
  have hdisj : Disjoint r.tail.dropLast.toFinset Q.tail.dropLast.toFinset := by
    rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
    have hwr : w ∈ r := mem_of_mem_tail_dropLast h1
    rw [hrmem] at hwr
    have hwH : w ∈ H.verts := by
      rcases hwr with hwp | hwq
      · rcases (H.mem_path_iff a c hac w).mp hwp with rfl | rfl | hm
        · exact H.branch_mem_verts a
        · exact H.branch_mem_verts c
        · exact H.int_subset_verts a c hac hm
      · rcases (H.mem_path_iff c b hbc.symm w).mp hwq with rfl | rfl | hm
        · exact H.branch_mem_verts c
        · exact H.branch_mem_verts b
        · exact H.int_subset_verts c b hbc.symm hm
    exact hQ.2.2.2.2 w h2 hwH
  obtain ⟨cyc, hcyc, hmem⟩ := cycle_of_two_paths r Q (H.φ a) (H.φ b) (H.φ.injective.ne hab)
    hrc hrnd hrh hrl hQ.2.1 hQ.1 hQ.2.2.1 hQ.2.2.2.1 hdisj (Or.inl hlen3)
  refine ⟨H.φ a, cyc, hcyc, fun v hv => ?_⟩
  simp only [K4Data.footprint, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_insert, Finset.mem_singleton]
  rcases (hmem v).mp hv with hvr | hvq
  · rw [hrmem] at hvr
    rcases hvr with hvp | hvq'
    · rcases (H.mem_path_iff a c hac v).mp hvp with rfl | rfl | hm
      · exact Or.inl (Or.inl ⟨a, Or.inl rfl, rfl⟩)
      · exact Or.inl (Or.inl ⟨c, Or.inr (Or.inr rfl), rfl⟩)
      · rw [H.int_eq_edge] at hm; exact Or.inl (Or.inr ⟨k4Edge a c hac, Or.inl rfl, hm⟩)
    · rcases (H.mem_path_iff c b hbc.symm v).mp hvq' with rfl | rfl | hm
      · exact Or.inl (Or.inl ⟨c, Or.inr (Or.inr rfl), rfl⟩)
      · exact Or.inl (Or.inl ⟨b, Or.inr (Or.inl rfl), rfl⟩)
      · rw [H.int_eq_edge, k4Edge_symm b c hbc] at hm; exact Or.inl (Or.inr ⟨k4Edge b c hbc, Or.inr rfl, hm⟩)
  · rcases mem_list_eq_head_or_last_or_mid hQ.2.2.1 hQ.2.2.2.1 hvq with rfl | rfl | hm
    · exact Or.inl (Or.inl ⟨a, Or.inl rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨b, Or.inr (Or.inl rfl), rfl⟩)
    · exact Or.inr (hQout v hm)

lemma K4Data.cycle_of_link2 {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x : Fin n} (hx : x ∈ H.int a b hab) {Q : List (Fin n)} {Out : Finset (Fin n)}
    (hQ : HAvoidPath H x (H.φ c) Q) (hQout : ∀ w ∈ Q.tail.dropLast, w ∈ Out) :
    ∃ u, ∃ cyc : G.Walk u u, cyc.IsCycle ∧
      ∀ v ∈ cyc.support, v ∈ H.footprint {a, c} {k4Edge a b hab, k4Edge a c hac} Out := by
  obtain ⟨pL, _, hpLc, hpLnd, hpLh, hpLl, _, _, _, _, hpLm, _, _, _, _⟩ := H.path_split a b hab hx
  have hpL_drop_disj : ∀ w ∈ pL.dropLast, w ∉ Q := by
    intro w hw hwQ
    have hne_x : w ≠ x := by
      have hne : pL ≠ [] := by intro h; rw [h] at hpLh; simp at hpLh
      have hlast : pL.getLast hne = x := by rw [List.getLast?_eq_some_getLast hne] at hpLl; exact Option.some.inj hpLl
      have hsp := List.dropLast_append_getLast hne; rw [hlast] at hsp
      rw [← hsp, List.nodup_append] at hpLnd
      exact fun hEq => hpLnd.2.2 _ hw _ (List.mem_singleton_self _) hEq
    have hwp : w ∈ pL := List.mem_of_mem_dropLast hw
    have hwH : w ∈ H.verts := by
      rcases hpLm w hwp with rfl | hm
      · exact H.branch_mem_verts a
      · exact H.int_subset_verts a b hab hm
    rcases mem_list_eq_head_or_last_or_mid hQ.2.2.1 hQ.2.2.2.1 hwQ with rfl | rfl | hm
    · exact hne_x rfl
    · rcases hpLm (H.φ c) hwp with h1 | h2
      · exact hac (H.φ.injective h1.symm)
      · exact H.int_disj_branch a b hab h2 c rfl
    · exact hQ.2.2.2.2 w hm hwH
  obtain ⟨hrc, hrnd, hrh, hrl, hrmem⟩ := path_concat pL Q (H.φ a) x (H.φ c)
    hpLc hpLnd hpLh hpLl hQ.2.1 hQ.1 hQ.2.2.1 hQ.2.2.2.1 hpL_drop_disj
  set r := pL.dropLast ++ Q
  have hlen3 : 3 ≤ r.length := by
    have hsub : ({H.φ a, x, H.φ c} : Finset (Fin n)) ⊆ r.toFinset := by
      intro w hw; rw [List.mem_toFinset, hrmem]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inl (List.mem_of_head? hpLh)
      · exact Or.inr (List.mem_of_head? hQ.2.2.1)
      · exact Or.inr (List.mem_of_getLast? hQ.2.2.2.1)
    have h3 : ({H.φ a, x, H.φ c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [(H.int_disj_branch a b hab hx a).symm, H.φ.injective.ne hac]),
          Finset.card_insert_of_notMem (by simp [H.int_disj_branch a b hab hx c]), Finset.card_singleton]
    have := Finset.card_le_card hsub; rw [List.toFinset_card_of_nodup hrnd, h3] at this; exact this
  have hdisj : Disjoint r.tail.dropLast.toFinset (H.path a c hac).tail.dropLast.toFinset := by
    rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
    have hwr : w ∈ r := mem_of_mem_tail_dropLast h1
    have hw_ac : w ∈ H.int a c hac := List.mem_toFinset.mpr h2
    rw [hrmem] at hwr
    rcases hwr with hwp | hwq
    · rcases hpLm w hwp with rfl | hm
      · exact H.int_disj_branch a c hac hw_ac a rfl
      · exact Finset.disjoint_left.mp
          (H.int_disj hab hac (k4Edge_ne_of_not_mem hab hac (Or.inr ⟨hab.symm, hbc⟩))) hm hw_ac
    · rcases mem_list_eq_head_or_last_or_mid hQ.2.2.1 hQ.2.2.2.1 hwq with rfl | rfl | hm
      · exact Finset.disjoint_left.mp
          (H.int_disj hab hac (k4Edge_ne_of_not_mem hab hac (Or.inr ⟨hab.symm, hbc⟩))) hx hw_ac
      · exact H.int_disj_branch a c hac hw_ac c rfl
      · exact hQ.2.2.2.2 w hm (H.int_subset_verts a c hac hw_ac)
  obtain ⟨cyc, hcyc, hmem⟩ := cycle_of_two_paths r (H.path a c hac) (H.φ a) (H.φ c)
    (H.φ.injective.ne hac) hrc hrnd hrh hrl
    (H.path_chain a c hac) (H.path_nodup a c hac) (H.path_head? a c hac) (H.path_getLast? a c hac)
    hdisj (Or.inl hlen3)
  refine ⟨H.φ a, cyc, hcyc, fun v hv => ?_⟩
  simp only [K4Data.footprint, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_insert, Finset.mem_singleton]
  rcases (hmem v).mp hv with hvr | hvac
  · rw [hrmem] at hvr
    rcases hvr with hvp | hvq
    · rcases hpLm v hvp with rfl | hm
      · exact Or.inl (Or.inl ⟨a, Or.inl rfl, rfl⟩)
      · rw [H.int_eq_edge] at hm; exact Or.inl (Or.inr ⟨k4Edge a b hab, Or.inl rfl, hm⟩)
    · rcases mem_list_eq_head_or_last_or_mid hQ.2.2.1 hQ.2.2.2.1 hvq with rfl | rfl | hm
      · rw [H.int_eq_edge] at hx; exact Or.inl (Or.inr ⟨k4Edge a b hab, Or.inl rfl, hx⟩)
      · exact Or.inl (Or.inl ⟨c, Or.inr rfl, rfl⟩)
      · exact Or.inr (hQout v hm)
  · rcases (H.mem_path_iff a c hac v).mp hvac with rfl | rfl | hm
    · exact Or.inl (Or.inl ⟨a, Or.inl rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨c, Or.inr rfl, rfl⟩)
    · rw [H.int_eq_edge] at hm; exact Or.inl (Or.inr ⟨k4Edge a c hac, Or.inr rfl, hm⟩)

lemma K4Data.cycle_of_T2m {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {a b c : Fin 4} (h : H.HasT2m a b c) :
    ∃ (hab : a ≠ b), ∃ u, ∃ cyc : G.Walk u u, cyc.IsCycle ∧
      ∀ v ∈ cyc.support, v ∈ H.footprint {c} {k4Edge a b hab} ∅ := by
  obtain ⟨hab, hca, hcb, x1, hx1, x2, hx2, h12, ha1, ha2⟩ := h
  obtain ⟨_, p2, _, hp2c, hp2nd, hp2m, hor⟩ := H.path_split2 a b hab hx1 hx2 h12
  have build_cyc : ∀ (y1 y2 : Fin n), p2.head? = some y1 → p2.getLast? = some y2 →
      y1 ≠ y2 → G.Adj y1 (H.φ c) → G.Adj y2 (H.φ c) →
      ∃ u, ∃ cyc : G.Walk u u, cyc.IsCycle ∧
        ∀ v ∈ cyc.support, v ∈ H.footprint {c} {k4Edge a b hab} ∅ := by
    intro y1 y2 hh2 hl2 hy12 hadj1 hadj2
    have hc_not_p2 : H.φ c ∉ p2 := fun hmem => H.int_disj_branch a b hab (hp2m _ hmem) c rfl
    have hlen2 : 2 ≤ p2.length := by
      cases p2 with
      | nil => simp at hh2
      | cons z t =>
        cases t with
        | nil => simp at hh2 hl2; exact absurd (hh2.symm.trans hl2) hy12
        | cons _ _ => simp
    have hch_c : (H.φ c :: p2).IsChain G.Adj := by
      cases hp : p2 with
      | nil => rw [hp] at hh2; simp at hh2
      | cons z rest =>
        rw [hp] at hh2 hp2c; simp only [List.head?_cons, Option.some.injEq] at hh2; subst z
        exact List.isChain_cons_cons.mpr ⟨hadj1.symm, hp2c⟩
    have hlast_c : (H.φ c :: p2).getLast? = some y2 := by
      have hne : p2 ≠ [] := by intro h; rw [h] at hh2; simp at hh2
      rw [List.getLast?_cons_of_ne_nil hne, hl2]
    obtain ⟨cyc, hcyc, hmem⟩ := cycle_of_list (H.φ c :: p2) (H.φ c) y2 (by simp; omega)
      (List.nodup_cons.mpr ⟨hc_not_p2, hp2nd⟩) hch_c rfl hlast_c hadj2
    refine ⟨H.φ c, cyc, hcyc, fun v hv => ?_⟩
    rw [hmem, List.mem_cons] at hv
    simp only [K4Data.footprint, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_singleton, Finset.notMem_empty, or_false]
    rcases hv with rfl | hvp
    · exact Or.inl ⟨c, rfl, rfl⟩
    · have := hp2m v hvp; rw [H.int_eq_edge] at this
      exact Or.inr ⟨k4Edge a b hab, rfl, this⟩
  rcases hor with ⟨_, _, _, _, hh2, hl2, _⟩ | ⟨_, _, _, _, hh2, hl2, _⟩
  · exact ⟨hab, build_cyc x1 x2 hh2 hl2 h12 ha1 ha2⟩
  · exact ⟨hab, build_cyc x2 x1 hh2 hl2 h12.symm ha2 ha1⟩

/-- If distinct `x ≠ y ∈ H.int a b` have an edge `x ~ φ c` and an `H`-avoiding path `y → φ d`
(`a, b, c, d` all distinct), then `G` has two vertex-disjoint cycles! -/
lemma K4Data.no_split_link2 {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (hNo2 : NoTwoDisjointCycles G)
    {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {x y : Fin n} (hx : x ∈ H.int a b hab) (hy : y ∈ H.int a b hab) (hxy : x ≠ y)
    (hxc : G.Adj x (H.φ c)) {Q : List (Fin n)} (hQ : HAvoidPath H y (H.φ d) Q) : False := by
  obtain ⟨p1, _, p3, _, _, _, hor⟩ := H.path_split2 a b hab hx hy hxy
  -- Helper: given pL (a' -> x') in {φ a'} ∪ int(a,b), pR (y' -> b') in {φ b'} ∪ int(a,b),
  -- disjoint pL and pR, edge x' ~ φ c' (or Q1) and HAvoidPath y' -> φ d' (Q2):
  have mk_cyc : ∀ (u1 u2 : Fin 4) (hu12 : u1 ≠ u2) (h_e : k4Edge u1 u2 hu12 ≠ k4Edge a b hab)
      (z : Fin n) (hz : z ∈ H.int a b hab)
      (p : List (Fin n)) (hpc : p.IsChain G.Adj) (hpnd : p.Nodup)
      (hph : p.head? = some (H.φ u1)) (hpl : p.getLast? = some z)
      (hpm : ∀ w ∈ p, w = H.φ u1 ∨ w ∈ H.int a b hab)
      (R : List (Fin n)) (hR : HAvoidPath H z (H.φ u2) R),
      ∃ cyc : G.Walk (H.φ u1) (H.φ u1), cyc.IsCycle ∧
        ∀ w ∈ cyc.support, w ∈ p ∨ w = H.φ u2 ∨ w ∈ H.int u1 u2 hu12 ∨ w ∈ R.tail.dropLast := by
    intro u1 u2 hu12 h_e z hz p hpc hpnd hph hpl hpm R hR
    have hp_drop_disj : ∀ w ∈ p.dropLast, w ∉ R := by
      intro w hw hwR
      have hne_z : w ≠ z := by
        have hne : p ≠ [] := by intro h; rw [h] at hph; simp at hph
        have hlast : p.getLast hne = z := by rw [List.getLast?_eq_some_getLast hne] at hpl; exact Option.some.inj hpl
        have hsp := List.dropLast_append_getLast hne; rw [hlast] at hsp
        rw [← hsp, List.nodup_append] at hpnd
        exact fun hEq => hpnd.2.2 _ hw _ (List.mem_singleton_self _) hEq
      have hwp := List.mem_of_mem_dropLast hw
      have hwH : w ∈ H.verts := by
        rcases hpm w hwp with rfl | hm
        · exact H.branch_mem_verts u1
        · exact H.int_subset_verts a b hab hm
      rcases mem_list_eq_head_or_last_or_mid hR.2.2.1 hR.2.2.2.1 hwR with rfl | rfl | hm
      · exact hne_z rfl
      · rcases hpm (H.φ u2) hwp with h1 | h2
        · exact hu12 (H.φ.injective h1.symm)
        · exact H.int_disj_branch a b hab h2 u2 rfl
      · exact hR.2.2.2.2 w hm hwH
    obtain ⟨hrc, hrnd, hrh, hrl, hrmem⟩ := path_concat p R (H.φ u1) z (H.φ u2)
      hpc hpnd hph hpl hR.2.1 hR.1 hR.2.2.1 hR.2.2.2.1 hp_drop_disj
    set r := p.dropLast ++ R
    have hlen3 : 3 ≤ r.length := by
      have hsub : ({H.φ u1, z, H.φ u2} : Finset (Fin n)) ⊆ r.toFinset := by
        intro w hw; rw [List.mem_toFinset, hrmem]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Or.inl (List.mem_of_head? hph)
        · exact Or.inr (List.mem_of_head? hR.2.2.1)
        · exact Or.inr (List.mem_of_getLast? hR.2.2.2.1)
      have h3 : ({H.φ u1, z, H.φ u2} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [(H.int_disj_branch a b hab hz u1).symm, H.φ.injective.ne hu12]),
            Finset.card_insert_of_notMem (by simp [H.int_disj_branch a b hab hz u2]), Finset.card_singleton]
      have := Finset.card_le_card hsub; rw [List.toFinset_card_of_nodup hrnd, h3] at this; exact this
    have hdisj : Disjoint r.tail.dropLast.toFinset (H.path u1 u2 hu12).tail.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2; rw [List.mem_toFinset] at h1 h2
      have hwr : w ∈ r := mem_of_mem_tail_dropLast h1
      have hw_12 : w ∈ H.int u1 u2 hu12 := List.mem_toFinset.mpr h2
      rw [hrmem] at hwr
      rcases hwr with hwp | hwr'
      · rcases hpm w hwp with rfl | hm
        · exact H.int_disj_branch u1 u2 hu12 hw_12 u1 rfl
        · exact Finset.disjoint_left.mp (H.int_disj hu12 hab h_e) hw_12 hm
      · rcases mem_list_eq_head_or_last_or_mid hR.2.2.1 hR.2.2.2.1 hwr' with rfl | rfl | hm
        · exact Finset.disjoint_left.mp (H.int_disj hu12 hab h_e) hw_12 hz
        · exact H.int_disj_branch u1 u2 hu12 hw_12 u2 rfl
        · exact hR.2.2.2.2 w hm (H.int_subset_verts u1 u2 hu12 hw_12)
    obtain ⟨cyc, hcyc, hmem⟩ := cycle_of_two_paths r (H.path u1 u2 hu12) (H.φ u1) (H.φ u2)
      (H.φ.injective.ne hu12) hrc hrnd hrh hrl
      (H.path_chain u1 u2 hu12) (H.path_nodup u1 u2 hu12) (H.path_head? u1 u2 hu12) (H.path_getLast? u1 u2 hu12)
      hdisj (Or.inl hlen3)
    refine ⟨cyc, hcyc, fun w hw => ?_⟩
    rcases (hmem w).mp hw with hwr | hwp12
    · rw [hrmem] at hwr
      rcases hwr with hwp | hwr'
      · exact Or.inl hwp
      · rcases mem_list_eq_head_or_last_or_mid hR.2.2.1 hR.2.2.2.1 hwr' with rfl | rfl | hm
        · exact Or.inl (List.mem_of_getLast? hpl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr hm))
    · rcases (H.mem_path_iff u1 u2 hu12 w).mp hwp12 with rfl | rfl | hm
      · exact Or.inl (List.mem_of_head? hph)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl hm))
  have hQ_xc : HAvoidPath H x (H.φ c) [x, H.φ c] :=
    ⟨by simp [H.int_disj_branch a b hab hx c], by simp [List.isChain_cons_cons, hxc], rfl, rfl, fun w hw => by simp at hw⟩
  rcases hor with ⟨h1c, h1nd, h1h, h1l, _, _, h3c, h3nd, h3h, h3l, h1m, h3m, hdisj13⟩ |
                  ⟨h1c, h1nd, h1h, h1l, _, _, h3c, h3nd, h3h, h3l, h1m, h3m, hdisj13⟩
  · -- x on p1 (a -> x), y on p3.reverse (b -> y)!
    obtain ⟨c1, hc1, hm1⟩ := mk_cyc a c hac (k4Edge_ne_of_not_mem hac hab (Or.inr ⟨hac.symm, hbc.symm⟩))
      x hx p1 h1c h1nd h1h h1l h1m [x, H.φ c] hQ_xc
    obtain ⟨c2, hc2, hm2⟩ := mk_cyc b d hbd (k4Edge_ne_of_not_mem hbd hab (Or.inr ⟨had.symm, hbd.symm⟩))
      y hy p3.reverse (chain_reverse (fun h => h.symm) h3c) (List.nodup_reverse.mpr h3nd)
      (by rw [head?_reverse_eq_getLast?, h3l]) (by rw [getLast?_reverse_eq_head?, h3h])
      (fun w hw => h3m w (List.mem_reverse.mp hw)) Q hQ
    obtain ⟨w, hw1, hw2⟩ := hNo2 _ _ c1 c2 hc1 hc2
    have h1 := hm1 w hw1; have h2 := hm2 w hw2
    simp only [List.tail_cons, List.dropLast_singleton, List.not_mem_nil, or_false] at h1
    have hw1H : w ∈ H.verts := by
      rcases h1 with h | rfl | h
      · rcases h1m w h with rfl | hm; exact H.branch_mem_verts a; exact H.int_subset_verts a b hab hm
      · exact H.branch_mem_verts c
      · exact H.int_subset_verts a c hac h
    rcases h2 with h2p | rfl | h2i | h2Q
    · rw [List.mem_reverse] at h2p
      rcases h1 with h1p | rfl | h1i
      · exact Finset.disjoint_left.mp hdisj13 (List.mem_toFinset.mpr h1p) (List.mem_toFinset.mpr h2p)
      · rcases h3m (H.φ c) h2p with h | h
        · exact hbc (H.φ.injective h.symm)
        · exact H.int_disj_branch a b hab h c rfl
      · rcases h3m w h2p with rfl | hm
        · exact H.int_disj_branch a c hac h1i b rfl
        · exact Finset.disjoint_left.mp
            (H.int_disj hac hab (k4Edge_ne_of_not_mem hac hab (Or.inr ⟨hac.symm, hbc.symm⟩))) h1i hm
    · rcases h1 with h1p | hEq | h1i
      · rcases h1m (H.φ d) h1p with h | h
        · exact had (H.φ.injective h.symm)
        · exact H.int_disj_branch a b hab h d rfl
      · exact hcd (H.φ.injective hEq.symm)
      · exact H.int_disj_branch a c hac h1i d rfl
    · rcases h1 with h1p | rfl | h1i
      · rcases h1m w h1p with rfl | hm
        · exact H.int_disj_branch b d hbd h2i a rfl
        · exact Finset.disjoint_left.mp
            (H.int_disj hab hbd (k4Edge_ne_of_not_mem hab hbd (Or.inl ⟨hab, had⟩))) hm h2i
      · exact H.int_disj_branch b d hbd h2i c rfl
      · exact Finset.disjoint_left.mp
          (H.int_disj hac hbd (k4Edge_ne_of_not_mem hac hbd (Or.inl ⟨hab, had⟩))) h1i h2i
    · exact hQ.2.2.2.2 w h2Q hw1H
  · -- y on p1 (a -> y), x on p3.reverse (b -> x)!
    obtain ⟨c1, hc1, hm1⟩ := mk_cyc b c hbc (k4Edge_ne_of_not_mem hbc hab (Or.inr ⟨hac.symm, hbc.symm⟩))
      x hx p3.reverse (chain_reverse (fun h => h.symm) h3c) (List.nodup_reverse.mpr h3nd)
      (by rw [head?_reverse_eq_getLast?, h3l]) (by rw [getLast?_reverse_eq_head?, h3h])
      (fun w hw => h3m w (List.mem_reverse.mp hw)) [x, H.φ c] hQ_xc
    obtain ⟨c2, hc2, hm2⟩ := mk_cyc a d had (k4Edge_ne_of_not_mem had hab (Or.inr ⟨had.symm, hbd.symm⟩))
      y hy p1 h1c h1nd h1h h1l h1m Q hQ
    obtain ⟨w, hw1, hw2⟩ := hNo2 _ _ c1 c2 hc1 hc2
    have h1 := hm1 w hw1; have h2 := hm2 w hw2
    simp only [List.tail_cons, List.dropLast_singleton, List.not_mem_nil, or_false] at h1
    have hw1H : w ∈ H.verts := by
      rcases h1 with h | rfl | h
      · rcases h3m w (List.mem_reverse.mp h) with rfl | hm; exact H.branch_mem_verts b; exact H.int_subset_verts a b hab hm
      · exact H.branch_mem_verts c
      · exact H.int_subset_verts b c hbc h
    rcases h2 with h2p | rfl | h2i | h2Q
    · rcases h1 with h1p | rfl | h1i
      · exact Finset.disjoint_left.mp hdisj13 (List.mem_toFinset.mpr h2p) (List.mem_toFinset.mpr (List.mem_reverse.mp h1p))
      · rcases h1m (H.φ c) h2p with h | h
        · exact hac (H.φ.injective h.symm)
        · exact H.int_disj_branch a b hab h c rfl
      · rcases h1m w h2p with rfl | hm
        · exact H.int_disj_branch b c hbc h1i a rfl
        · exact Finset.disjoint_left.mp
            (H.int_disj hbc hab (k4Edge_ne_of_not_mem hbc hab (Or.inr ⟨hac.symm, hbc.symm⟩))) h1i hm
    · rcases h1 with h1p | hEq | h1i
      · rcases h3m (H.φ d) (List.mem_reverse.mp h1p) with h | h
        · exact hbd (H.φ.injective h.symm)
        · exact H.int_disj_branch a b hab h d rfl
      · exact hcd (H.φ.injective hEq.symm)
      · exact H.int_disj_branch b c hbc h1i d rfl
    · rcases h1 with h1p | rfl | h1i
      · rcases h3m w (List.mem_reverse.mp h1p) with rfl | hm
        · exact H.int_disj_branch a d had h2i b rfl
        · exact Finset.disjoint_left.mp
            (H.int_disj hab had (k4Edge_ne_of_not_mem hab had (Or.inr ⟨hab.symm, hbd⟩))) hm h2i
      · exact H.int_disj_branch a d had h2i c rfl
      · exact Finset.disjoint_left.mp
          (H.int_disj hbc had (k4Edge_ne_of_not_mem hbc had (Or.inl ⟨hab.symm, hbd⟩))) h1i h2i
    · exact hQ.2.2.2.2 w h2Q hw1H

/-- Rule B: `HasT1 H a b ∧ HasT2 H a b c ∧ HasT2 H a b d` is impossible (either disjoint cycles
via `no_split_link2`, or a `K₅`-subdivision on `{φ a, φ b, φ c, φ d, x}`). -/
lemma K4Data.no_k5_triple {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (hNo2 : NoTwoDisjointCycles G) (hNoK : ¬ HasKuratowski G)
    {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : H.HasT1 a b) (h2c : H.HasT2 a b c) (h2d : H.HasT2 a b d) : False := by
  obtain ⟨_, hadj_ab, _⟩ := h1
  obtain ⟨_, _, _, x, hx, hxc⟩ := h2c
  obtain ⟨_, _, _, y, hy, hyd⟩ := h2d
  by_cases hxy : x = y
  · subst hxy
    apply hNoK; left
    obtain ⟨pL, pR, hpLc, hpLnd, hpLh, hpLl, hpRc, hpRnd, hpRh, hpRl,
      _, _, hpLR, hpLmid, hpRmid⟩ := H.path_split a b hab hx
    let φFun : Fin 5 → Fin n := ![H.φ a, H.φ b, H.φ c, H.φ d, x]
    have hφ_inj : Function.Injective φFun := by
      intro p q h; fin_cases p <;> fin_cases q <;> dsimp [φFun] at h ⊢
      all_goals
        first
        | rfl
        | exact absurd (H.φ.injective h) hab | exact absurd (H.φ.injective h) hab.symm
        | exact absurd (H.φ.injective h) hac | exact absurd (H.φ.injective h) hac.symm
        | exact absurd (H.φ.injective h) had | exact absurd (H.φ.injective h) had.symm
        | exact absurd (H.φ.injective h) hbc | exact absurd (H.φ.injective h) hbc.symm
        | exact absurd (H.φ.injective h) hbd | exact absurd (H.φ.injective h) hbd.symm
        | exact absurd (H.φ.injective h) hcd | exact absurd (H.φ.injective h) hcd.symm
        | exact absurd h.symm (H.int_disj_branch a b hab hx _)
        | exact absurd h (H.int_disj_branch a b hab hx _)
    let φ5 : Fin 5 ↪ Fin n := ⟨φFun, hφ_inj⟩
    let P5 : Edge K5 → List (Fin n) := fun e =>
      if e.val = (0, 1) then [H.φ a, H.φ b]
      else if e.val = (0, 2) then H.path a c hac
      else if e.val = (0, 3) then H.path a d had
      else if e.val = (0, 4) then pL
      else if e.val = (1, 2) then H.path b c hbc
      else if e.val = (1, 3) then H.path b d hbd
      else if e.val = (1, 4) then pR.reverse
      else if e.val = (2, 3) then H.path c d hcd
      else if e.val = (2, 4) then [H.φ c, x]
      else [H.φ d, x]
    have hmid_cases : ∀ (e : Edge K5) (w : Fin n), w ∈ (P5 e).tail.dropLast →
        (e.val = (0, 2) ∧ w ∈ H.int a c hac) ∨
        (e.val = (0, 3) ∧ w ∈ H.int a d had) ∨
        (e.val = (0, 4) ∧ w ∈ pL.tail.dropLast) ∨
        (e.val = (1, 2) ∧ w ∈ H.int b c hbc) ∨
        (e.val = (1, 3) ∧ w ∈ H.int b d hbd) ∨
        (e.val = (1, 4) ∧ w ∈ pR.tail.dropLast) ∨
        (e.val = (2, 3) ∧ w ∈ H.int c d hcd) := by
      intro e w hw
      rcases e with ⟨⟨p, q⟩, hlt, _⟩
      fin_cases p <;> fin_cases q <;> simp at hlt
      · simp [P5] at hw
      · exact Or.inl ⟨rfl, List.mem_toFinset.mpr hw⟩
      · exact Or.inr (Or.inl ⟨rfl, List.mem_toFinset.mpr hw⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, List.mem_toFinset.mpr hw⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, List.mem_toFinset.mpr hw⟩))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))))
        change w ∈ pR.reverse.tail.dropLast at hw; rw [tail_dropLast_reverse, List.mem_reverse] at hw; exact hw
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, List.mem_toFinset.mpr hw⟩)))))
      · simp [P5] at hw
      · simp [P5] at hw
    let etag : Fin n → Fin 7 := fun w =>
      if w ∈ H.int a c hac then 0
      else if w ∈ H.int a d had then 1
      else if w ∈ pL.tail.dropLast then 2
      else if w ∈ H.int b c hbc then 3
      else if w ∈ H.int b d hbd then 4
      else if w ∈ pR.tail.dropLast then 5
      else 6
    have hdisj6 : ∀ (u1 u2 v1 v2 : Fin 4) (hu : u1 ≠ u2) (hv : v1 ≠ v2),
        ((u1 ≠ v1 ∧ u1 ≠ v2) ∨ (u2 ≠ v1 ∧ u2 ≠ v2)) → ∀ w ∈ H.int u1 u2 hu, w ∉ H.int v1 v2 hv :=
      fun u1 u2 v1 v2 hu hv hne w h1 h2 =>
        Finset.disjoint_left.mp (H.int_disj hu hv (k4Edge_ne_of_not_mem hu hv hne)) h1 h2
    have hval_of_etag : ∀ (e : Edge K5) (w : Fin n), w ∈ (P5 e).tail.dropLast →
        e.val = match etag w with
          | 0 => (0, 2) | 1 => (0, 3) | 2 => (0, 4) | 3 => (1, 2) | 4 => (1, 3) | 5 => (1, 4) | 6 => (2, 3) := by
      intro e w hw
      rcases hmid_cases e w hw with ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩
      · simp [etag, h, he]
      · have h0 := hdisj6 a d a c had hac (Or.inr ⟨had.symm, hcd.symm⟩) w h
        simp [etag, h0, h, he]
      · have hI := (hpLmid w h).1
        have h0 := hdisj6 a b a c hab hac (Or.inr ⟨hab.symm, hbc⟩) w hI
        have h1 := hdisj6 a b a d hab had (Or.inr ⟨hab.symm, hbd⟩) w hI
        simp [etag, h0, h1, h, he]
      · have h0 := hdisj6 b c a c hbc hac (Or.inl ⟨hab.symm, hbc⟩) w h
        have h1 := hdisj6 b c a d hbc had (Or.inl ⟨hab.symm, hbd⟩) w h
        have h2 : w ∉ pL.tail.dropLast := fun h' => hdisj6 b c a b hbc hab (Or.inr ⟨hac.symm, hbc.symm⟩) w h (hpLmid w h').1
        simp [etag, h0, h1, h2, h, he]
      · have h0 := hdisj6 b d a c hbd hac (Or.inl ⟨hab.symm, hbc⟩) w h
        have h1 := hdisj6 b d a d hbd had (Or.inl ⟨hab.symm, hbd⟩) w h
        have h2 : w ∉ pL.tail.dropLast := fun h' => hdisj6 b d a b hbd hab (Or.inr ⟨had.symm, hbd.symm⟩) w h (hpLmid w h').1
        have h3 := hdisj6 b d b c hbd hbc (Or.inr ⟨hbd.symm, hcd.symm⟩) w h
        simp [etag, h0, h1, h2, h3, h, he]
      · have hI := (hpRmid w h).1
        have h0 := hdisj6 a b a c hab hac (Or.inr ⟨hab.symm, hbc⟩) w hI
        have h1 := hdisj6 a b a d hab had (Or.inr ⟨hab.symm, hbd⟩) w hI
        have h2 : w ∉ pL.tail.dropLast := fun h' => (hpLmid w h').2 (hpLR w (mem_of_mem_tail_dropLast h') (mem_of_mem_tail_dropLast h))
        have h3 := hdisj6 a b b c hab hbc (Or.inl ⟨hab, hac⟩) w hI
        have h4 := hdisj6 a b b d hab hbd (Or.inl ⟨hab, had⟩) w hI
        simp [etag, h0, h1, h2, h3, h4, h, he]
      · have h0 := hdisj6 c d a c hcd hac (Or.inr ⟨had.symm, hcd.symm⟩) w h
        have h1 := hdisj6 c d a d hcd had (Or.inl ⟨hac.symm, hcd⟩) w h
        have h2 : w ∉ pL.tail.dropLast := fun h' => hdisj6 c d a b hcd hab (Or.inl ⟨hac.symm, hbc.symm⟩) w h (hpLmid w h').1
        have h3 := hdisj6 c d b c hcd hbc (Or.inr ⟨hbd.symm, hcd.symm⟩) w h
        have h4 := hdisj6 c d b d hcd hbd (Or.inl ⟨hbc.symm, hcd⟩) w h
        have h5 : w ∉ pR.tail.dropLast := fun h' => hdisj6 c d a b hcd hab (Or.inl ⟨hac.symm, hbc.symm⟩) w h (hpRmid w h').1
        simp [etag, h0, h1, h2, h3, h4, h5, he]
    refine ⟨φ5, P5, ?_, ?_, ?_⟩
    · intro e
      rcases e with ⟨⟨p, q⟩, hlt, _⟩
      fin_cases p <;> fin_cases q <;> simp at hlt
      · exact ⟨by simp [P5, List.isChain_cons_cons, hadj_ab], by simp [P5, H.φ.injective.ne hab], by simp [P5, φ5, φFun], by simp [P5, φ5, φFun]⟩
      · exact ⟨H.path_chain a c hac, H.path_nodup a c hac, H.path_head? a c hac, H.path_getLast? a c hac⟩
      · exact ⟨H.path_chain a d had, H.path_nodup a d had, H.path_head? a d had, H.path_getLast? a d had⟩
      · exact ⟨hpLc, hpLnd, hpLh, hpLl⟩
      · exact ⟨H.path_chain b c hbc, H.path_nodup b c hbc, H.path_head? b c hbc, H.path_getLast? b c hbc⟩
      · exact ⟨H.path_chain b d hbd, H.path_nodup b d hbd, H.path_head? b d hbd, H.path_getLast? b d hbd⟩
      · exact ⟨chain_reverse (fun h => h.symm) hpRc, List.nodup_reverse.mpr hpRnd,
          by dsimp [P5, φ5, φFun]; rw [head?_reverse_eq_getLast?, hpRl],
          by dsimp [P5, φ5, φFun]; rw [getLast?_reverse_eq_head?, hpRh]⟩
      · exact ⟨H.path_chain c d hcd, H.path_nodup c d hcd, H.path_head? c d hcd, H.path_getLast? c d hcd⟩
      · exact ⟨by simp [P5, List.isChain_cons_cons, hxc.symm], by simp [P5, (H.int_disj_branch a b hab hx c).symm], by simp [P5, φ5, φFun], by simp [P5, φ5, φFun]⟩
      · exact ⟨by simp [P5, List.isChain_cons_cons, hyd.symm], by simp [P5, (H.int_disj_branch a b hab hx d).symm], by simp [P5, φ5, φFun], by simp [P5, φ5, φFun]⟩
    · intro e w hw
      rintro ⟨t, ht⟩
      have hwt : w = H.φ a ∨ w = H.φ b ∨ w = H.φ c ∨ w = H.φ d ∨ w = x := by
        fin_cases t <;> simp [φ5, φFun] at ht
        · exact Or.inl ht.symm
        · exact Or.inr (Or.inl ht.symm)
        · exact Or.inr (Or.inr (Or.inl ht.symm))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ht.symm)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ht.symm)))
      have kill_other : ∀ (u1 u2 : Fin 4) (hu : u1 ≠ u2),
          ((u1 ≠ a ∧ u1 ≠ b) ∨ (u2 ≠ a ∧ u2 ≠ b)) → w ∈ H.int u1 u2 hu → False := by
        intro u1 u2 hu hne hI
        rcases hwt with rfl | rfl | rfl | rfl | hwx
        · exact H.int_disj_branch u1 u2 hu hI a rfl
        · exact H.int_disj_branch u1 u2 hu hI b rfl
        · exact H.int_disj_branch u1 u2 hu hI c rfl
        · exact H.int_disj_branch u1 u2 hu hI d rfl
        · exact hdisj6 u1 u2 a b hu hab hne w hI (hwx ▸ hx)
      rcases hmid_cases e w hw with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact kill_other a c hac (Or.inr ⟨hac.symm, hbc.symm⟩) h
      · exact kill_other a d had (Or.inr ⟨had.symm, hbd.symm⟩) h
      · obtain ⟨h1, h2⟩ := hpLmid w h
        rcases hwt with rfl | rfl | rfl | rfl | rfl
        · exact H.int_disj_branch a b hab h1 a rfl
        · exact H.int_disj_branch a b hab h1 b rfl
        · exact H.int_disj_branch a b hab h1 c rfl
        · exact H.int_disj_branch a b hab h1 d rfl
        · exact h2 rfl
      · exact kill_other b c hbc (Or.inr ⟨hac.symm, hbc.symm⟩) h
      · exact kill_other b d hbd (Or.inr ⟨had.symm, hbd.symm⟩) h
      · obtain ⟨h1, h2⟩ := hpRmid w h
        rcases hwt with rfl | rfl | rfl | rfl | rfl
        · exact H.int_disj_branch a b hab h1 a rfl
        · exact H.int_disj_branch a b hab h1 b rfl
        · exact H.int_disj_branch a b hab h1 c rfl
        · exact H.int_disj_branch a b hab h1 d rfl
        · exact h2 rfl
      · exact kill_other c d hcd (Or.inl ⟨hac.symm, hbc.symm⟩) h
    · intro e₁ e₂ hne
      rw [Finset.disjoint_left]; intro w hw1 hw2
      exact hne (Subtype.ext ((hval_of_etag e₁ w (List.mem_toFinset.mp hw1)).trans
        (hval_of_etag e₂ w (List.mem_toFinset.mp hw2)).symm))
  · have hQd : HAvoidPath H y (H.φ d) [y, H.φ d] :=
      ⟨by simp [H.int_disj_branch a b hab hy d], by simp [List.isChain_cons_cons, hyd], rfl, rfl, fun w hw => by simp at hw⟩
    exact H.no_split_link2 hNo2 hab hac had hbc hbd hcd hx hy hxy hxc hQd

/-- Cut-edge parity lemma: if a cycle `c` has at most one cut edge `(t₀, w₀)` between `X` and `Xᶜ`,
then `c` stays wholly inside `X` or wholly outside `X`. -/
lemma cycle_cannot_cross_unique_cut {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : c.IsCycle) (X : Finset (Fin n)) (t₀ w₀ : Fin n)
    (hcut : ∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b → a ∈ X → b ∉ X → a = t₀ ∧ b = w₀) :
    (∀ v ∈ c.support, v ∈ X) ∨ (∀ v ∈ c.support, v ∉ X) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨⟨v_out, hv_out_c, hv_out⟩, ⟨v_in, hv_in_c, hv_in⟩⟩ := hboth
  obtain ⟨l, hlen, hnd, hch, hhead, ⟨b, hlast, hbv⟩, hmem⟩ := cycle_rotate_head hc hv_in_c
  have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hl0 : l[0]'(by omega) = v_in := by
    have : l.head? = some (l[0]'(by omega)) := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rw [hhead] at this; exact Option.some.inj this.symm
  have hll : l[l.length - 1]'(by omega) = b := by
    have : l.getLast? = some (l[l.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    rw [hlast] at this; exact Option.some.inj this.symm
  have hl_inj : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j :=
    fun i j hi hj h => congr_arg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
  -- Find first index p > 0 with l[p] ∉ X (leaving X at p - 1 -> p):
  have hex_out : ∃ k, ∃ hk : k < l.length, l[k]'hk ∉ X := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hmem v_out).mpr hv_out_c)
    exact ⟨k, hk, hv_out⟩
  let p := Nat.find hex_out
  obtain ⟨hp_lt, hp_out⟩ := Nat.find_spec hex_out
  have hp_pos : 0 < p := by
    by_contra h0; have hp0 : p = 0 := by omega
    have h1 : l[p]'hp_lt = v_in := by rw [← hl0]; congr 1
    exact hp_out (h1.symm ▸ hv_in)
  have hp1_in : l[p - 1]'(by omega) ∈ X := by
    by_contra hout; exact Nat.find_min hex_out (by omega : p - 1 < p) ⟨by omega, hout⟩
  have hp_adj : G.Adj (l[p - 1]'(by omega)) (l[p]'hp_lt) := by
    have h1 := list_isChain_getElem hch (p - 1) (by omega)
    have h2 : l[(p - 1) + 1]'(by omega) = l[p]'hp_lt := by congr 1; omega
    rwa [h2] at h1
  obtain ⟨hp1_eq, hp_eq⟩ := hcut _ ((hmem _).mp (List.getElem_mem (by omega)))
    _ ((hmem _).mp (List.getElem_mem hp_lt)) hp_adj hp1_in hp_out
  -- Find last index q ≥ p with l[q] ∉ X (re-entering X at q -> (q + 1) % l.length):
  have hq_ex : ∃ q, ∃ (_hqp : p ≤ q) (hq_lt : q < l.length), l[q]'hq_lt ∉ X ∧
      l[(q + 1) % l.length]'(Nat.mod_lt _ (by omega)) ∈ X := by
    -- Take the largest q < l.length with l[q] ∉ X!
    let P_q : ℕ → Prop := fun k => ∃ hk : k < l.length, l[k]'hk ∉ X
    let q := Nat.findGreatest P_q (l.length - 1)
    have hq_spec : P_q q := Nat.findGreatest_spec (m := p) (by omega) ⟨hp_lt, hp_out⟩
    have hq_ge : p ≤ q := Nat.le_findGreatest (by omega) ⟨hp_lt, hp_out⟩
    obtain ⟨hq_lt, hq_out⟩ := hq_spec
    refine ⟨q, hq_ge, hq_lt, hq_out, ?_⟩
    by_cases hql : q + 1 = l.length
    · have hmod : (q + 1) % l.length = 0 := by rw [hql, Nat.mod_self]
      have h1 : l[(q + 1) % l.length]'(Nat.mod_lt _ (by omega)) = v_in := by rw [← hl0]; congr 1
      rw [h1]; exact hv_in
    · have hmod : (q + 1) % l.length = q + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : l[(q + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[q + 1]'(by omega) := by congr 1
      rw [h1]
      by_contra hout
      have := Nat.le_findGreatest (P := P_q) (n := l.length - 1) (m := q + 1) (by omega) ⟨by omega, hout⟩
      omega
  obtain ⟨q, hqp, hq_lt, hq_out, hq1_in⟩ := hq_ex
  let q1 := (q + 1) % l.length
  have hq1_lt : q1 < l.length := Nat.mod_lt _ (by omega)
  have hq_adj : G.Adj (l[q1]'hq1_lt) (l[q]'hq_lt) := by
    by_cases hql : q + 1 = l.length
    · have hq1_0 : q1 = 0 := by dsimp [q1]; rw [hql, Nat.mod_self]
      have hq_eq' : l[q]'hq_lt = b := by rw [← hll]; congr 1; omega
      have hq1_eq' : l[q1]'hq1_lt = v_in := by rw [← hl0]; congr 1
      rw [hq1_eq', hq_eq']; exact hbv.symm
    · have hq1_s : q1 = q + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 := list_isChain_getElem hch q (by omega)
      have h2 : l[q1]'hq1_lt = l[q + 1]'(by omega) := by congr 1
      rw [h2]; exact h1.symm
  obtain ⟨hq1_eq, hq_eq⟩ := hcut _ ((hmem _).mp (List.getElem_mem hq1_lt))
    _ ((hmem _).mp (List.getElem_mem hq_lt)) hq_adj hq1_in hq_out
  -- Now l[p] = w₀ = l[q] ⇒ p = q, and l[p - 1] = t₀ = l[(q + 1) % len] ⇒ p - 1 = (p + 1) % len!
  have hpq : p = q := hl_inj p q hp_lt hq_lt (hp_eq.trans hq_eq.symm)
  have hp1_q1 : p - 1 = q1 := hl_inj (p - 1) q1 (by omega) hq1_lt (hp1_eq.trans hq1_eq.symm)
  subst hpq
  by_cases hpl : p + 1 = l.length
  · have hq1_0 : q1 = 0 := by dsimp [q1]; rw [hpl, Nat.mod_self]
    omega
  · have hq1_s : q1 = p + 1 := Nat.mod_eq_of_lt (by omega)
    omega

/-- No cycle can live wholly inside a path `L` using only consecutive edges of `L`. -/
lemma no_cycle_in_path {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : c.IsCycle) (L : List (Fin n)) (hnd : L.Nodup)
    (hsub : ∀ v ∈ c.support, v ∈ L)
    (hstep : ∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b →
      (a, b) ∈ L.zip L.tail ∨ (b, a) ∈ L.zip L.tail) : False := by
  have hL_inj : ∀ i j (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj → i = j :=
    fun i j hi hj h => congr_arg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
  -- Pick maximum index m in L achieved by c.support!
  let P_m : ℕ → Prop := fun k => ∃ hk : k < L.length, L[k]'hk ∈ c.support
  obtain ⟨m0, hm0, hm0_eq⟩ := List.getElem_of_mem (hsub u (Walk.start_mem_support c))
  let M := Nat.findGreatest P_m (L.length - 1)
  have hM_spec : P_m M := Nat.findGreatest_spec (m := m0) (by omega) ⟨hm0, hm0_eq ▸ Walk.start_mem_support c⟩
  obtain ⟨hM_lt, hM_in⟩ := hM_spec
  obtain ⟨x, y, hxy, hxc, hyc, hMx, hMy⟩ := cycle_vertex_two_neighbors hc hM_in
  have nbr_eq_prev : ∀ z ∈ c.support, G.Adj (L[M]'hM_lt) z →
      ∃ hM1 : M - 1 < L.length, z = L[M - 1]'hM1 := by
    intro z hzc hMz
    have hzip := hstep _ hM_in z hzc hMz
    have hidx_adj : ∀ (p q : Fin n), (p, q) ∈ L.zip L.tail →
        ∃ k, ∃ hk : k + 1 < L.length, p = L[k]'(by omega) ∧ q = L[k + 1]'hk := by
      intro p q h
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem h
      have hlen_z : (L.zip L.tail).length = L.length - 1 := by simp [List.length_zip, List.length_tail]
      have hk1 : k + 1 < L.length := by omega
      have h1 : (L.zip L.tail)[k]'hk = (L[k]'(by omega), L[k + 1]'hk1) := by simp [List.getElem_zip, List.getElem_tail]
      rw [h1] at hkeq; exact ⟨k, hk1, (Prod.mk.inj hkeq).1.symm, (Prod.mk.inj hkeq).2.symm⟩
    rcases hzip with h1 | h2
    · obtain ⟨k, hk1, hpk, hqk⟩ := hidx_adj _ _ h1
      have hMk : M = k := hL_inj M k hM_lt (by omega) hpk
      subst hMk
      -- Then z = L[M + 1] ∈ c.support, contradicting maximality of M!
      have hle := Nat.le_findGreatest (P := P_m) (n := L.length - 1) (m := M + 1) (by omega) ⟨hk1, hqk ▸ hzc⟩
      omega
    · obtain ⟨k, hk1, hpk, hqk⟩ := hidx_adj _ _ h2
      have hMk : M = k + 1 := hL_inj M (k + 1) hM_lt hk1 hqk
      refine ⟨by omega, ?_⟩
      rw [hpk]; congr 1; omega
  obtain ⟨h1, hxe⟩ := nbr_eq_prev x hxc hMx
  obtain ⟨_, hye⟩ := nbr_eq_prev y hyc hMy
  exact hxy (hxe.trans hye.symm)

/-- Master acyclicity theorem: if NO bridge survives in `G - {φ i, φ j}` (allowing at most 1 single
`T2` chord from `H.int i j` to `{φ k, φ l}`), then `G - {φ i, φ j}` has NO cycle! -/
lemma K4Data.no_cycle_avoid_pair {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (hNo2 : NoTwoDisjointCycles G) (hNoK : ¬ HasKuratowski G)
    (hAvoid : ∀ S : Finset (Fin n), S.card ≤ 2 → HasCycleAvoid G S)
    (hmin : ∀ v : Fin n, 3 ≤ (G.neighborFinset v).card)
    {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hnoT1 : ¬ H.HasT1 k l)
    (hnoT3i : ¬ H.HasT3 i k l) (hnoT3j : ¬ H.HasT3 j k l)
    (hnoT4 : ∀ a b : Fin 4, ∀ hab : a ≠ b, k4Edge a b hab ≠ k4Edge k l hkl → ¬ H.HasT4 a b)
    (hnoT2_other : ∀ a b w : Fin 4, ∀ hab : a ≠ b, (w = k ∨ w = l) →
      k4Edge a b hab ≠ k4Edge i j hij → ¬ H.HasT2 a b w)
    (hnoT2m_k : ¬ H.HasT2m i j k) (hnoT2m_l : ¬ H.HasT2m i j l)
    (hnoT2_both : ¬ (H.HasT2 i j k ∧ H.HasT2 i j l)) :
    ¬ HasCycleAvoid G {H.φ i, H.φ j} := by
  rintro ⟨u, c, hc, hnav⟩
  have h4 : ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l := by
    intro t
    have : ({i, j, k, l} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hik, hil]),
          Finset.card_insert_of_notMem (by simp [hjk, hjl]),
          Finset.card_insert_of_notMem (by simp [hkl]), Finset.card_singleton]
    have huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [this, Fintype.card_fin])
    have ht : t ∈ ({i, j, k, l} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ t
    simpa using ht
  -- Step 1: c stays wholly inside H.verts (cannot enter any component T of G - H.verts)!
  have hc_in_H : ∀ v ∈ c.support, v ∈ H.verts := by
    intro r hrc
    by_contra hrH
    have hrU : r ∈ Finset.univ \ H.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrH⟩
    set T := H.comp r hrU
    -- Show |(H.att r hrU) \ {φ i, φ j}| ≤ 1:
    have hatt_le1 : ∃ w₀ : Fin n, ∀ w ∈ H.att r hrU, w ≠ H.φ i → w ≠ H.φ j → w = w₀ := by
      rcases H.comp_classify hNo2 hNoK hAvoid hmin r hrU with
          ⟨a, b, c', hab, hbc', hac', hatt⟩ | ⟨a, b, c', d', hab, hca, hcb, hda, hdb, hcd', x, hxI, hatt⟩
      · -- T3(a, b, c'): cannot contain BOTH k and l!
        have hnot_kl : ¬ (H.φ k ∈ H.att r hrU ∧ H.φ l ∈ H.att r hrU) := by
          rintro ⟨hkA, hlA⟩
          have hsub : {H.φ a, H.φ b, H.φ c'} = H.att r hrU := hatt.symm
          have h4_eq : ∀ z : Fin 4, H.φ z ∈ ({H.φ a, H.φ b, H.φ c'} : Finset (Fin n)) ↔ z = a ∨ z = b ∨ z = c' := by
            intro z; simp [H.φ.injective.eq_iff]
          have h3_card : ({a, b, c'} : Finset (Fin 4)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hac']),
                Finset.card_insert_of_notMem (by simp [hbc']), Finset.card_singleton]
          have hkl_in : k ∈ ({a, b, c'} : Finset (Fin 4)) ∧ l ∈ ({a, b, c'} : Finset (Fin 4)) := by
            rw [← hsub] at hkA hlA
            exact ⟨by simpa [h4_eq] using hkA, by simpa [h4_eq] using hlA⟩
          -- Third element of {a, b, c'} must be i or j!
          by_cases hi_in : i ∈ ({a, b, c'} : Finset (Fin 4))
          · have hset : ({a, b, c'} : Finset (Fin 4)) = {i, k, l} := by
              apply Finset.eq_of_subset_of_card_le
              · intro z hz
                rcases h4 z with hz_eq | hz_eq | hz_eq | hz_eq
                · subst z; simp
                · subst z; exfalso
                  have hsub4 : ({i, j, k, l} : Finset (Fin 4)) ⊆ {a, b, c'} := by
                    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                    rcases ht with ht | ht | ht | ht <;> subst t
                    · exact hi_in
                    · exact hz
                    · exact hkl_in.1
                    · exact hkl_in.2
                  have h4c : ({i, j, k, l} : Finset (Fin 4)).card = 4 := by
                    rw [Finset.card_insert_of_notMem (by simp [hij, hik, hil]),
                        Finset.card_insert_of_notMem (by simp [hjk, hjl]),
                        Finset.card_insert_of_notMem (by simp [hkl]), Finset.card_singleton]
                  have := Finset.card_le_card hsub4; omega
                · subst z; simp
                · subst z; simp
              · rw [h3_card, Finset.card_insert_of_notMem (by simp [hik, hil]),
                    Finset.card_insert_of_notMem (by simp [hkl]), Finset.card_singleton]
            apply hnoT3i
            refine ⟨hik, hkl, hil, r, hrU, ?_⟩
            rw [hatt]
            have : ({H.φ a, H.φ b, H.φ c'} : Finset (Fin n)) = ({a, b, c'} : Finset (Fin 4)).image H.φ := by
              simp [Finset.image_insert]
            rw [this, hset]; simp [Finset.image_insert]
          · have hj_in : j ∈ ({a, b, c'} : Finset (Fin 4)) := by
              by_contra hj_not
              have hsub2 : ({a, b, c'} : Finset (Fin 4)) ⊆ {k, l} := by
                intro z hz; rcases h4 z with hz_eq | hz_eq | hz_eq | hz_eq <;> subst z
                · exact absurd hz hi_in
                · exact absurd hz hj_not
                · simp
                · simp
              have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
            have hset : ({a, b, c'} : Finset (Fin 4)) = {j, k, l} := by
              apply Finset.eq_of_subset_of_card_le
              · intro z hz
                rcases h4 z with hz_eq | hz_eq | hz_eq | hz_eq <;> subst z
                · exact absurd hz hi_in
                · simp
                · simp
                · simp
              · rw [h3_card, Finset.card_insert_of_notMem (by simp [hjk, hjl]),
                    Finset.card_insert_of_notMem (by simp [hkl]), Finset.card_singleton]
            apply hnoT3j
            refine ⟨hjk, hkl, hjl, r, hrU, ?_⟩
            rw [hatt]
            have : ({H.φ a, H.φ b, H.φ c'} : Finset (Fin n)) = ({a, b, c'} : Finset (Fin 4)).image H.φ := by
              simp [Finset.image_insert]
            rw [this, hset]; simp [Finset.image_insert]
        -- Since {φ a, φ b, φ c'} doesn't contain both φ k and φ l, at most one of φ k, φ l is in it!
        by_cases hkA : H.φ k ∈ H.att r hrU
        · refine ⟨H.φ k, fun w hw hwi hwj => ?_⟩
          have hw_orig : w ∈ H.att r hrU := hw
          rw [hatt] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          have hbr : ∃ t : Fin 4, w = H.φ t := by
            rcases hw with rfl | rfl | rfl; exact ⟨a, rfl⟩; exact ⟨b, rfl⟩; exact ⟨c', rfl⟩
          obtain ⟨t, rfl⟩ := hbr
          rcases h4 t with ht | ht | ht | ht <;> subst t
          · exact absurd rfl hwi
          · exact absurd rfl hwj
          · rfl
          · exact absurd ⟨hkA, hw_orig⟩ hnot_kl
        · refine ⟨H.φ l, fun w hw hwi hwj => ?_⟩
          have hw_orig : w ∈ H.att r hrU := hw
          rw [hatt] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          have hbr : ∃ t : Fin 4, w = H.φ t := by
            rcases hw with rfl | rfl | rfl; exact ⟨a, rfl⟩; exact ⟨b, rfl⟩; exact ⟨c', rfl⟩
          obtain ⟨t, rfl⟩ := hbr
          rcases h4 t with ht | ht | ht | ht <;> subst t
          · exact absurd rfl hwi
          · exact absurd rfl hwj
          · exact absurd hw_orig hkA
          · rfl
      · -- T4(a, b): by hnoT4, k4Edge a b hab = k4Edge k l hkl, so {c', d'} = {i, j}!
        have hsame : k4Edge a b hab = k4Edge k l hkl := by
          by_contra hne
          exact hnoT4 a b hab hne ⟨hab, c', d', hca, hcb, hda, hdb, hcd', r, hrU, x, hxI, hatt⟩
        have hcd_ij : (c' = i ∨ c' = j) ∧ (d' = i ∨ d' = j) := by
          rw [k4Edge_eq_iff] at hsame
          rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · constructor <;> [rcases h4 c' with rfl | rfl | rfl | rfl; rcases h4 d' with rfl | rfl | rfl | rfl]
            all_goals first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hca | exact absurd rfl hcb | exact absurd rfl hda | exact absurd rfl hdb
          · constructor <;> [rcases h4 c' with rfl | rfl | rfl | rfl; rcases h4 d' with rfl | rfl | rfl | rfl]
            all_goals first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hca | exact absurd rfl hcb | exact absurd rfl hda | exact absurd rfl hdb
        refine ⟨x, fun w hw hwi hwj => ?_⟩
        rw [hatt] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · rfl
        · rcases hcd_ij.1 with rfl | rfl; exact absurd rfl hwi; exact absurd rfl hwj
        · rcases hcd_ij.2 with rfl | rfl; exact absurd rfl hwi; exact absurd rfl hwj
    obtain ⟨w₀, hw₀⟩ := hatt_le1
    -- Also find the unique t₀ ∈ T adjacent to w₀ (if any):
    have hex_t0 : ∃ t₀ : Fin n, ∀ a ∈ c.support, ∀ b ∈ c.support,
        G.Adj a b → a ∈ T → b ∉ T → a = t₀ ∧ b = w₀ := by
      by_cases hex : ∃ t ∈ T, G.Adj t w₀
      · obtain ⟨t₀, ht₀T, ht₀w⟩ := hex
        refine ⟨t₀, fun a _ b hbc hab haT hbT => ?_⟩
        have hbH : b ∈ H.verts := by
          by_contra hbnotH
          exact hbT (compIn_closed hrU haT (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbnotH⟩) hab)
        have hbA : b ∈ H.att r hrU := Finset.mem_filter.mpr ⟨hbH, a, haT, hab⟩
        have hbi : b ≠ H.φ i := fun h => hnav b hbc (by simp [h])
        have hbj : b ≠ H.φ j := fun h => hnav b hbc (by simp [h])
        have hbw : b = w₀ := hw₀ b hbA hbi hbj
        subst hbw
        exact ⟨H.comp_unique_edge hNo2 r hrU hbH haT ht₀T hab ht₀w, rfl⟩
      · refine ⟨r, fun a _ b hbc hab haT hbT => ?_⟩
        have hbH : b ∈ H.verts := by
          by_contra hbnotH
          exact hbT (compIn_closed hrU haT (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbnotH⟩) hab)
        have hbA : b ∈ H.att r hrU := Finset.mem_filter.mpr ⟨hbH, a, haT, hab⟩
        have hbi : b ≠ H.φ i := fun h => hnav b hbc (by simp [h])
        have hbj : b ≠ H.φ j := fun h => hnav b hbc (by simp [h])
        have hbw : b = w₀ := hw₀ b hbA hbi hbj
        exact absurd ⟨a, haT, hbw ▸ hab⟩ hex
    obtain ⟨t₀, hcut⟩ := hex_t0
    rcases cycle_cannot_cross_unique_cut hc T t₀ w₀ hcut with hIn | hOut
    · exact H.comp_acyclic hNo2 r hrU c hc hIn
    · exact hOut r hrc (mem_compIn_self hrU)
  -- Step 2: Every edge G.Adj a b inside c.support is either an H-edge or a T2(i, j, k/l) chord!
  have hc_edge_class : ∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b →
      H.IsHEdge a b ∨
      ((a ∈ H.int i j hij ∧ (b = H.φ k ∨ b = H.φ l)) ∨
       (b ∈ H.int i j hij ∧ (a = H.φ k ∨ a = H.φ l))) := by
    intro a hac b hbc hab
    by_cases hH : H.IsHEdge a b
    · exact Or.inl hH
    · right
      rcases H.chord_classify hNo2 hNoK (hc_in_H a hac) (hc_in_H b hbc) hab hH with
          ⟨p, q, hpq, rfl, rfl, hlen3⟩ | ⟨p, q, w, hpq, hwp, hwq, hcases⟩
      · -- T1(p, q): neither p nor q is i or j, so {p, q} = {k, l}, contradicting hnoT1!
        exfalso
        have hpi : p ≠ i := fun h => hnav _ hac (by simp [h])
        have hpj : p ≠ j := fun h => hnav _ hac (by simp [h])
        have hqi : q ≠ i := fun h => hnav _ hbc (by simp [h])
        have hqj : q ≠ j := fun h => hnav _ hbc (by simp [h])
        rcases h4 p with rfl | rfl | rfl | rfl
        · exact hpi rfl
        · exact hpj rfl
        · rcases h4 q with rfl | rfl | rfl | rfl
          · exact hqi rfl
          · exact hqj rfl
          · exact hpq rfl
          · exact hnoT1 ⟨hpq, hab, hlen3⟩
        · rcases h4 q with rfl | rfl | rfl | rfl
          · exact hqi rfl
          · exact hqj rfl
          · exact hnoT1 (H.hasT1_symm ⟨hpq, hab, hlen3⟩)
          · exact hpq rfl
      · -- T2(p, q, w): w ∉ {i, j} so w ∈ {k, l}; by hnoT2_other, k4Edge p q = k4Edge i j!
        have hw_kl : w = k ∨ w = l := by
          have hwi : w ≠ i := by
            rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact fun h => hnav _ hbc (by simp [h])
            · exact fun h => hnav _ hac (by simp [h])
          have hwj : w ≠ j := by
            rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact fun h => hnav _ hbc (by simp [h])
            · exact fun h => hnav _ hac (by simp [h])
          rcases h4 w with rfl | rfl | rfl | rfl
          · exact absurd rfl hwi
          · exact absurd rfl hwj
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hT2 : H.HasT2 p q w := by
          rcases hcases with ⟨haI, rfl⟩ | ⟨hbI, rfl⟩
          · exact ⟨hpq, hwp, hwq, a, haI, hab⟩
          · exact ⟨hpq, hwp, hwq, b, hbI, hab.symm⟩
        have hsame : k4Edge p q hpq = k4Edge i j hij := by
          by_contra hne
          exact hnoT2_other p q w hpq hw_kl hne hT2
        rcases hcases with ⟨haI, rfl⟩ | ⟨hbI, rfl⟩
        · left; rw [H.int_eq_edge, hsame, ← H.int_eq_edge] at haI
          exact ⟨haI, hw_kl.imp (congr_arg H.φ) (congr_arg H.φ)⟩
        · right; rw [H.int_eq_edge, hsame, ← H.int_eq_edge] at hbI
          exact ⟨hbI, hw_kl.imp (congr_arg H.φ) (congr_arg H.φ)⟩
  -- Helper: any H-edge (a, b) with a ∈ H.int u1 u2 lies on H.P (k4Edge u1 u2)!
  have hEdge_of_int : ∀ (u1 u2 : Fin 4) (hu : u1 ≠ u2) (a b : Fin n),
      a ∈ H.int u1 u2 hu → H.IsHEdge a b →
      b ∈ H.path u1 u2 hu ∧
      ((a, b) ∈ (H.path u1 u2 hu).zip (H.path u1 u2 hu).tail ∨
       (b, a) ∈ (H.path u1 u2 hu).zip (H.path u1 u2 hu).tail) := by
    intro u1 u2 hu a b haI ⟨e, he⟩
    have ha_in_e : a ∈ H.P e := by
      rcases he with h1 | h2
      · exact (List.of_mem_zip h1).1
      · exact List.mem_of_mem_tail (List.of_mem_zip h2).2
    have hb_in_e : b ∈ H.P e := by
      rcases he with h1 | h2
      · exact List.mem_of_mem_tail (List.of_mem_zip h1).2
      · exact (List.of_mem_zip h2).1
    have he_eq : e = k4Edge u1 u2 hu := by
      rcases mem_list_eq_head_or_last_or_mid (H.head e) (H.last e) ha_in_e with h1 | h2 | hm
      · exact absurd h1 (H.int_disj_branch u1 u2 hu haI e.val.1)
      · exact absurd h2 (H.int_disj_branch u1 u2 hu haI e.val.2)
      · by_contra hne
        rw [H.int_eq_edge] at haI
        exact Finset.disjoint_left.mp (H.mid_disj e (k4Edge u1 u2 hu) hne) (List.mem_toFinset.mpr hm) haI
    subst he_eq
    have hzip_rev : ∀ (l : List (Fin n)) (p q : Fin n),
        (p, q) ∈ l.zip l.tail → (q, p) ∈ l.reverse.zip l.reverse.tail := by
      intro l p q h
      obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem h
      have hlen_z : (l.zip l.tail).length = l.length - 1 := by simp [List.length_zip, List.length_tail]
      have hm_lt : m < l.length - 1 := by omega
      have h1 : (l.zip l.tail)[m]'hm = (l[m]'(by omega), l[m + 1]'(by omega)) := by simp [List.getElem_zip, List.getElem_tail]
      rw [h1] at hmeq
      have hpq := Prod.mk.inj hmeq
      let idx := l.length - 2 - m
      have hlt2 : idx < (l.reverse.zip l.reverse.tail).length := by simp [idx, List.length_zip, List.length_reverse, List.length_tail]; omega
      have hget2 : (l.reverse.zip l.reverse.tail)[idx]'hlt2 = (q, p) := by
        simp only [List.getElem_zip, List.getElem_tail, List.getElem_reverse, Prod.mk.injEq]
        constructor
        · rw [← hpq.2]; congr 1; omega
        · rw [← hpq.1]; congr 1; omega
      rw [← hget2]; exact List.getElem_mem hlt2
    unfold K4Data.path
    by_cases hlt : u1 < u2
    · have hke : k4Edge u1 u2 hu = ⟨(u1, u2), hlt, hu⟩ := by unfold k4Edge; rw [dif_pos hlt]
      simp only [hlt, ↓reduceDIte]
      rw [hke] at hb_in_e he
      exact ⟨hb_in_e, he⟩
    · have h21 : u2 < u1 := lt_of_le_of_ne (le_of_not_gt hlt) hu.symm
      have hke : k4Edge u1 u2 hu = ⟨(u2, u1), h21, hu.symm⟩ := by unfold k4Edge; rw [dif_neg hlt]
      simp only [hlt, ↓reduceDIte]
      rw [hke] at hb_in_e he
      exact ⟨List.mem_reverse.mpr hb_in_e, by
        rcases he with h1 | h2; exact Or.inr (hzip_rev _ _ _ h1); exact Or.inl (hzip_rev _ _ _ h2)⟩
  -- Step 3: c cannot cross into H.int i j hij (at most 1 chord from H.int i j to {φ k, φ l})!
  have hc_not_int_ij : ∀ v ∈ c.support, v ∉ H.int i j hij := by
    have hex_cut : ∃ t₀ w₀ : Fin n, ∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b →
        a ∈ H.int i j hij → b ∉ H.int i j hij → a = t₀ ∧ b = w₀ := by
      -- At most one pair (a, b) with a ∈ H.int i j hij, b ∈ {φ k, φ l}, G.Adj a b!
      by_cases hex : ∃ a ∈ H.int i j hij, ∃ b, (b = H.φ k ∨ b = H.φ l) ∧ G.Adj a b
      · obtain ⟨t₀, ht₀I, w₀, hw₀_kl, ht₀w⟩ := hex
        refine ⟨t₀, w₀, fun a hac b hbc hab haI hbI => ?_⟩
        -- Since b ∈ c.support (so b ≠ φ i, φ j), (a, b) CANNOT be an H-edge!
        have hb_kl : b = H.φ k ∨ b = H.φ l := by
          rcases hc_edge_class a hac b hbc hab with hHe | ⟨_, h⟩ | ⟨hbI', _⟩
          · obtain ⟨hbP, _⟩ := hEdge_of_int i j hij a b haI hHe
            rcases (H.mem_path_iff i j hij b).mp hbP with rfl | rfl | hm
            · exact absurd (by simp) (hnav _ hbc)
            · exact absurd (by simp) (hnav _ hbc)
            · exact absurd hm hbI
          · exact h
          · exact absurd hbI' hbI
        have hbw : b = w₀ := by
          rcases hw₀_kl with rfl | rfl <;> rcases hb_kl with rfl | rfl
          · rfl
          · exact absurd ⟨⟨hij, hik.symm, hjk.symm, t₀, ht₀I, ht₀w⟩, ⟨hij, hil.symm, hjl.symm, a, haI, hab⟩⟩ hnoT2_both
          · exact absurd ⟨⟨hij, hik.symm, hjk.symm, a, haI, hab⟩, ⟨hij, hil.symm, hjl.symm, t₀, ht₀I, ht₀w⟩⟩ hnoT2_both
          · rfl
        subst hbw
        have hat : a = t₀ := by
          by_contra hne
          rcases hw₀_kl with rfl | rfl
          · exact hnoT2m_k ⟨hij, hik.symm, hjk.symm, a, haI, t₀, ht₀I, hne, hab, ht₀w⟩
          · exact hnoT2m_l ⟨hij, hil.symm, hjl.symm, a, haI, t₀, ht₀I, hne, hab, ht₀w⟩
        exact ⟨hat, rfl⟩
      · refine ⟨H.φ i, H.φ j, fun a hac b hbc hab haI hbI => ?_⟩
        rcases hc_edge_class a hac b hbc hab with hHe | ⟨_, hkl'⟩ | ⟨hbI', _⟩
        · obtain ⟨hbP, _⟩ := hEdge_of_int i j hij a b haI hHe
          rcases (H.mem_path_iff i j hij b).mp hbP with rfl | rfl | hm
          · exact absurd (by simp) (hnav _ hbc)
          · exact absurd (by simp) (hnav _ hbc)
          · exact absurd hm hbI
        · exact absurd ⟨a, haI, b, hkl', hab⟩ hex
        · exact absurd hbI' hbI
    obtain ⟨t₀, w₀, hcut⟩ := hex_cut
    rcases cycle_cannot_cross_unique_cut hc (H.int i j hij) t₀ w₀ hcut with hIn | hOut
    · exfalso
      refine no_cycle_in_path hc (H.path i j hij) (H.path_nodup i j hij)
        (fun v hv => (H.mem_path_iff i j hij v).mpr (Or.inr (Or.inr (hIn v hv))))
        fun a hac b hbc hab => ?_
      rcases hc_edge_class a hac b hbc hab with hHe | ⟨_, hbkl⟩ | ⟨_, hakl⟩
      · exact (hEdge_of_int i j hij a b (hIn a hac) hHe).2
      · rcases hbkl with rfl | rfl
        · exact absurd rfl (H.int_disj_branch i j hij (hIn _ hbc) k)
        · exact absurd rfl (H.int_disj_branch i j hij (hIn _ hbc) l)
      · rcases hakl with rfl | rfl
        · exact absurd rfl (H.int_disj_branch i j hij (hIn _ hac) k)
        · exact absurd rfl (H.int_disj_branch i j hij (hIn _ hac) l)
    · exact hOut
  -- Step 4: Now EVERY edge of c is an H-edge!
  have hc_only_H : ∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b → H.IsHEdge a b := by
    intro a hac b hbc hab
    rcases hc_edge_class a hac b hbc hab with hHe | ⟨haI, _⟩ | ⟨hbI, _⟩
    · exact hHe
    · exact absurd haI (hc_not_int_ij a hac)
    · exact absurd hbI (hc_not_int_ij b hbc)
  -- Step 5: c cannot enter any of the 4 dangling interiors int(i,k), int(i,l), int(j,k), int(j,l)!
  have kill_dangling : ∀ (p q : Fin 4) (hpq : p ≠ q), (p = i ∨ p = j) → (q = k ∨ q = l) →
      ∀ v ∈ c.support, v ∉ H.int p q hpq := by
    intro p q hpq hp_ij hq_kl
    -- In H.path p q, there is a unique vertex t₀ ∈ H.int p q adjacent along H.path p q to H.φ q!
    set L := H.path p q hpq
    have hnd : L.Nodup := H.path_nodup p q hpq
    have hh : L.head? = some (H.φ p) := H.path_head? p q hpq
    have hl : L.getLast? = some (H.φ q) := H.path_getLast? p q hpq
    have hL_inj : ∀ a b (ha : a < L.length) (hb : b < L.length), L[a]'ha = L[b]'hb → a = b :=
      fun a b ha hb h => congr_arg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
    have hneL : L ≠ [] := by intro h; rw [h] at hh; simp at hh
    have hlen2 : 2 ≤ L.length := by
      cases hL : L with
      | nil => exact absurd hL hneL
      | cons x t =>
        cases t with
        | nil => rw [hL] at hh hl; simp at hh hl; exact absurd (hh.symm.trans hl) (H.φ.injective.ne hpq)
        | cons _ _ => simp
    have hLlast : L[L.length - 1]'(by omega) = H.φ q := by
      have : L.getLast? = some (L[L.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast hneL, List.getLast_eq_getElem]
      rw [hl] at this; exact Option.some.inj this.symm
    let t₀ := L[L.length - 2]'(by omega)
    have hcut : ∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b →
        a ∈ H.int p q hpq → b ∉ H.int p q hpq → a = t₀ ∧ b = H.φ q := by
      intro a hac b hbc hab haI hbI
      obtain ⟨hbP, hzip⟩ := hEdge_of_int p q hpq a b haI (hc_only_H a hac b hbc hab)
      have hbq : b = H.φ q := by
        rcases (H.mem_path_iff p q hpq b).mp hbP with rfl | rfl | hm
        · rcases hp_ij with rfl | rfl <;> exact absurd (by simp) (hnav _ hbc)
        · rfl
        · exact absurd hm hbI
      subst hbq
      have hidx_adj : ∀ (x y : Fin n), (x, y) ∈ L.zip L.tail →
          ∃ m, ∃ hm1 : m + 1 < L.length, x = L[m]'(by omega) ∧ y = L[m + 1]'hm1 := by
        intro x y h
        obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem h
        have hlen_z : (L.zip L.tail).length = L.length - 1 := by simp [List.length_zip, List.length_tail]
        have hm1 : m + 1 < L.length := by omega
        have h1 : (L.zip L.tail)[m]'hm = (L[m]'(by omega), L[m + 1]'hm1) := by simp [List.getElem_zip, List.getElem_tail]
        rw [h1] at hmeq; exact ⟨m, hm1, (Prod.mk.inj hmeq).1.symm, (Prod.mk.inj hmeq).2.symm⟩
      rcases hzip with h1 | h2
      · obtain ⟨m, hm1, ha_eq, hq_eq⟩ := hidx_adj a (H.φ q) h1
        have hm_last : m + 1 = L.length - 1 := hL_inj (m + 1) (L.length - 1) hm1 (by omega) (hq_eq.symm.trans hLlast.symm)
        refine ⟨?_, rfl⟩
        rw [ha_eq]; dsimp [t₀]; congr 1; omega
      · obtain ⟨m, hm1, hq_eq, _⟩ := hidx_adj (H.φ q) a h2
        have hm_last : m = L.length - 1 := hL_inj m (L.length - 1) (by omega) (by omega) (hq_eq.symm.trans hLlast.symm)
        omega
    rcases cycle_cannot_cross_unique_cut hc (H.int p q hpq) t₀ (H.φ q) hcut with hIn | hOut
    · exfalso
      exact no_cycle_in_path hc L hnd
        (fun v hv => (H.mem_path_iff p q hpq v).mpr (Or.inr (Or.inr (hIn v hv))))
        (fun a hac b hbc hab => (hEdge_of_int p q hpq a b (hIn a hac) (hc_only_H a hac b hbc hab)).2)
    · exact hOut
  have hc_no_ik := kill_dangling i k hik (Or.inl rfl) (Or.inl rfl)
  have hc_no_il := kill_dangling i l hil (Or.inl rfl) (Or.inr rfl)
  have hc_no_jk := kill_dangling j k hjk (Or.inr rfl) (Or.inl rfl)
  have hc_no_jl := kill_dangling j l hjl (Or.inr rfl) (Or.inr rfl)
  -- Step 6: Therefore c lives wholly inside H.path k l hkl using only edges of H.path k l hkl!
  have hc_in_Pkl : ∀ v ∈ c.support, v ∈ H.path k l hkl := by
    intro v hv
    rcases H.mem_verts_cases (hc_in_H v hv) with ⟨t, rfl⟩ | ⟨a, b, hab, hvI⟩
    · rcases h4 t with ht | ht | ht | ht <;> subst t
      · exact absurd (by simp) (hnav _ hv)
      · exact absurd (by simp) (hnav _ hv)
      · exact (H.mem_path_iff k l hkl _).mpr (Or.inl rfl)
      · exact (H.mem_path_iff k l hkl _).mpr (Or.inr (Or.inl rfl))
    · by_cases hsame : k4Edge a b hab = k4Edge k l hkl
      · rw [H.int_eq_edge, hsame, ← H.int_eq_edge] at hvI
        exact (H.mem_path_iff k l hkl v).mpr (Or.inr (Or.inr hvI))
      · exfalso
        have check_edge : ∀ (x y : Fin 4) (hxy : x ≠ y), k4Edge a b hab = k4Edge x y hxy →
            v ∈ H.int x y hxy := fun x y hxy hEq => by
          rw [H.int_eq_edge, ← hEq, ← H.int_eq_edge]; exact hvI
        rcases h4 a with ha | ha | ha | ha <;> rcases h4 b with hb | hb | hb | hb
        all_goals
          subst a; subst b
          first
          | exact hab rfl
          | exact hsame rfl
          | exact hsame (k4Edge_symm k l hkl)
          | exact hc_not_int_ij v hv (check_edge i j hij rfl)
          | exact hc_not_int_ij v hv (check_edge i j hij (k4Edge_symm i j hij))
          | exact hc_no_ik v hv (check_edge i k hik rfl)
          | exact hc_no_ik v hv (check_edge i k hik (k4Edge_symm i k hik))
          | exact hc_no_il v hv (check_edge i l hil rfl)
          | exact hc_no_il v hv (check_edge i l hil (k4Edge_symm i l hil))
          | exact hc_no_jk v hv (check_edge j k hjk rfl)
          | exact hc_no_jk v hv (check_edge j k hjk (k4Edge_symm j k hjk))
          | exact hc_no_jl v hv (check_edge j l hjl rfl)
          | exact hc_no_jl v hv (check_edge j l hjl (k4Edge_symm j l hjl))
  refine no_cycle_in_path hc (H.path k l hkl) (H.path_nodup k l hkl) hc_in_Pkl fun a hac b hbc hab => ?_
  have hHe := hc_only_H a hac b hbc hab
  rcases (H.mem_path_iff k l hkl a).mp (hc_in_Pkl a hac) with rfl | rfl | haI
  · rcases (H.mem_path_iff k l hkl b).mp (hc_in_Pkl b hbc) with h | rfl | hbI
    · exact absurd h.symm (G.ne_of_adj hab)
    · -- Edge (φ k, φ l) is an H-edge! Since ¬ HasT1 k l, (H.path k l).length = 2 so it IS in zip!
      have hlen2 : (H.path k l hkl).length = 2 := by
        by_contra hne2
        have hge3 : 3 ≤ (H.path k l hkl).length := by
          cases hp : H.path k l hkl with
          | nil => have := H.path_head? k l hkl; rw [hp] at this; simp at this
          | cons x t =>
            cases t with
            | nil =>
              have h1 := H.path_head? k l hkl; have h2 := H.path_getLast? k l hkl
              rw [hp] at h1 h2; simp at h1 h2; exact absurd (h1.symm.trans h2) (H.φ.injective.ne hkl)
            | cons y r =>
              cases r with
              | nil => rw [hp] at hne2; exact absurd rfl hne2
              | cons _ _ => simp
        exact hnoT1 ⟨hkl, hab, hge3⟩
      cases hp : H.path k l hkl with
      | nil => rw [hp] at hlen2; simp at hlen2
      | cons x t =>
        cases t with
        | nil => rw [hp] at hlen2; simp at hlen2
        | cons y r =>
          cases r with
          | cons _ _ => rw [hp] at hlen2; simp at hlen2
          | nil =>
            have h1 := H.path_head? k l hkl; have h2 := H.path_getLast? k l hkl
            rw [hp] at h1 h2; simp at h1 h2; subst x; subst y
            left; simp
    · exact (hEdge_of_int k l hkl b (H.φ k) hbI (by rcases hHe with ⟨e, h1 | h2⟩; exact ⟨e, Or.inr h1⟩; exact ⟨e, Or.inl h2⟩)).2.symm
  · rcases (H.mem_path_iff k l hkl b).mp (hc_in_Pkl b hbc) with rfl | h | hbI
    · have hlen2 : (H.path k l hkl).length = 2 := by
        by_contra hne2
        have hge3 : 3 ≤ (H.path k l hkl).length := by
          cases hp : H.path k l hkl with
          | nil => have := H.path_head? k l hkl; rw [hp] at this; simp at this
          | cons x t =>
            cases t with
            | nil =>
              have h1 := H.path_head? k l hkl; have h2 := H.path_getLast? k l hkl
              rw [hp] at h1 h2; simp at h1 h2; exact absurd (h1.symm.trans h2) (H.φ.injective.ne hkl)
            | cons y r =>
              cases r with
              | nil => rw [hp] at hne2; exact absurd rfl hne2
              | cons _ _ => simp
        exact hnoT1 ⟨hkl, hab.symm, hge3⟩
      cases hp : H.path k l hkl with
      | nil => rw [hp] at hlen2; simp at hlen2
      | cons x t =>
        cases t with
        | nil => rw [hp] at hlen2; simp at hlen2
        | cons y r =>
          cases r with
          | cons _ _ => rw [hp] at hlen2; simp at hlen2
          | nil =>
            have h1 := H.path_head? k l hkl; have h2 := H.path_getLast? k l hkl
            rw [hp] at h1 h2; simp at h1 h2; subst x; subst y
            right; simp
    · exact absurd h.symm (G.ne_of_adj hab)
    · exact (hEdge_of_int k l hkl b (H.φ l) hbI (by rcases hHe with ⟨e, h1 | h2⟩; exact ⟨e, Or.inr h1⟩; exact ⟨e, Or.inl h2⟩)).2.symm
  · exact (hEdge_of_int k l hkl a b haI hHe).2

/-! ### Part 4G: 5-Case Bridge Contradiction, Lovász's Theorem, and `OMA.solution` -/

lemma fin4_other_two {a b : Fin 4} (hab : a ≠ b) :
    ∃ c d : Fin 4, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

lemma fin4_other_one {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | decide

lemma fin4_cases_four {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (t : Fin 4) : t = i ∨ t = j ∨ t = k ∨ t = l := by
  have h4 : ({i, j, k, l} : Finset (Fin 4)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik, hil]),
        Finset.card_insert_of_notMem (by simp [hjk, hjl]),
        Finset.card_insert_of_notMem (by simp [hkl]), Finset.card_singleton]
  have huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [h4, Fintype.card_fin])
  have ht : t ∈ ({i, j, k, l} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ t
  simpa using ht

lemma K4Data.hAvoidPath_edge {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {u v : Fin n} (huv : G.Adj u v) : HAvoidPath H u v [u, v] :=
  ⟨by simp [G.ne_of_adj huv], by simp [List.isChain_cons_cons, huv], rfl, rfl, by simp⟩

lemma K4Data.cycle_T1 {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {a b : Fin 4} (hab : a ≠ b) (h : H.HasT1 a b) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧
      ∀ v ∈ c.support, v ∈ H.footprint {a, b} {k4Edge a b hab} ∅ := by
  obtain ⟨_, hadj, hlen⟩ := h
  exact H.cycle_of_link1_short hab (H.hAvoidPath_edge hadj) (by simp) (Or.inl hlen)

lemma K4Data.cycle_T2_left {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : H.HasT2 a b c) :
    ∃ u, ∃ cyc : G.Walk u u, cyc.IsCycle ∧
      ∀ v ∈ cyc.support, v ∈ H.footprint {a, c} {k4Edge a b hab, k4Edge a c hac} ∅ := by
  obtain ⟨_, _, _, x, hx, hadj⟩ := h
  exact H.cycle_of_link2 hab hac hbc hx (H.hAvoidPath_edge hadj) (by simp)

lemma K4Data.cycle_T2_right {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : H.HasT2 a b c) :
    ∃ u, ∃ cyc : G.Walk u u, cyc.IsCycle ∧
      ∀ v ∈ cyc.support, v ∈ H.footprint {b, c} {k4Edge a b hab, k4Edge b c hbc} ∅ := by
  obtain ⟨u, cyc, hcyc, hsub⟩ := H.cycle_T2_left hab.symm hbc hac (H.hasT2_symm h)
  refine ⟨u, cyc, hcyc, fun v hv => ?_⟩
  have h1 := hsub v hv
  rwa [k4Edge_symm a b hab] at h1

lemma K4Data.cycle_T3_short {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {a b c : Fin 4} {r : Fin n} {hr : r ∈ Finset.univ \ H.verts}
    (hatt : H.att r hr = {H.φ a, H.φ b, H.φ c})
    {p q : Fin 4} (hpq : p ≠ q)
    (hp : p = a ∨ p = b ∨ p = c) (hq : q = a ∨ q = b ∨ q = c) :
    ∃ u, ∃ cyc : G.Walk u u, cyc.IsCycle ∧
      ∀ v ∈ cyc.support, v ∈ H.footprint {p, q} {k4Edge p q hpq} (H.comp r hr) := by
  have hpA : H.φ p ∈ H.att r hr := by
    rw [hatt]; rcases hp with rfl | rfl | rfl <;> simp
  have hqA : H.φ q ∈ H.att r hr := by
    rw [hatt]; rcases hq with rfl | rfl | rfl <;> simp
  obtain ⟨Q, hQ, hlen, hQout⟩ := H.comp_hAvoidPath r hr hpA hqA (H.φ.injective.ne hpq)
  exact H.cycle_of_link1_short hpq hQ hQout (Or.inr hlen)

lemma K4Data.cycle_T3_tri {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {a b c : Fin 4} {r : Fin n} {hr : r ∈ Finset.univ \ H.verts}
    (hatt : H.att r hr = {H.φ a, H.φ b, H.φ c})
    {p q z : Fin 4} (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z)
    (hp : p = a ∨ p = b ∨ p = c) (hq : q = a ∨ q = b ∨ q = c) :
    ∃ u, ∃ cyc : G.Walk u u, cyc.IsCycle ∧
      ∀ v ∈ cyc.support, v ∈ H.footprint {p, q, z} {k4Edge p z hpz, k4Edge q z hqz} (H.comp r hr) := by
  have hpA : H.φ p ∈ H.att r hr := by
    rw [hatt]; rcases hp with rfl | rfl | rfl <;> simp
  have hqA : H.φ q ∈ H.att r hr := by
    rw [hatt]; rcases hq with rfl | rfl | rfl <;> simp
  obtain ⟨Q, hQ, _, hQout⟩ := H.comp_hAvoidPath r hr hpA hqA (H.φ.injective.ne hpq)
  exact H.cycle_of_link1_tri hpq hpz hqz hQ hQout

lemma K4Data.cycle_T4_cd {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {c d : Fin 4} (hcd : c ≠ d) {r x : Fin n} {hr : r ∈ Finset.univ \ H.verts}
    (hatt : H.att r hr = {x, H.φ c, H.φ d}) :
    ∃ u, ∃ cyc : G.Walk u u, cyc.IsCycle ∧
      ∀ v ∈ cyc.support, v ∈ H.footprint {c, d} {k4Edge c d hcd} (H.comp r hr) := by
  have hcA : H.φ c ∈ H.att r hr := by rw [hatt]; simp
  have hdA : H.φ d ∈ H.att r hr := by rw [hatt]; simp
  obtain ⟨Q, hQ, hlen, hQout⟩ := H.comp_hAvoidPath r hr hcA hdA (H.φ.injective.ne hcd)
  exact H.cycle_of_link1_short hcd hQ hQout (Or.inr hlen)

lemma K4Data.cycle_T4_link2 {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    {a b c d : Fin 4} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    {r x : Fin n} {hr : r ∈ Finset.univ \ H.verts} (hx : x ∈ H.int a b hab)
    (hatt : H.att r hr = {x, H.φ c, H.φ d})
    {p q : Fin 4} (hpq : p ≠ q) (hp : p = a ∨ p = b) (hq : q = c ∨ q = d) :
    ∃ u, ∃ cyc : G.Walk u u, cyc.IsCycle ∧
      ∀ v ∈ cyc.support, v ∈ H.footprint {p, q} {k4Edge a b hab, k4Edge p q hpq} (H.comp r hr) := by
  have hxA : x ∈ H.att r hr := by rw [hatt]; simp
  have hqA : H.φ q ∈ H.att r hr := by rw [hatt]; rcases hq with rfl | rfl <;> simp
  obtain ⟨Q, hQ, _, hQout⟩ := H.comp_hAvoidPath r hr hxA hqA (H.int_disj_branch a b hab hx q)
  rcases hp with hp_eq | hp_eq
  · subst p
    have hbq : b ≠ q := by rcases hq with hq_eq | hq_eq <;> subst q; exact hcb.symm; exact hdb.symm
    exact H.cycle_of_link2 hab hpq hbq hx hQ hQout
  · subst p
    have haq : a ≠ q := by rcases hq with hq_eq | hq_eq <;> subst q; exact hca.symm; exact hda.symm
    obtain ⟨u, cyc, hcyc, hsub⟩ := H.cycle_of_link2 hab.symm hpq haq (by rw [H.int_symm]; exact hx) hQ hQout
    refine ⟨u, cyc, hcyc, fun v hv => ?_⟩
    have h1 := hsub v hv
    rwa [k4Edge_symm a b hab] at h1

lemma K4Data.k4_bridge_contra {n : ℕ} {G : SimpleGraph (Fin n)} (H : K4Data G)
    (hNo2 : NoTwoDisjointCycles G) (hNoK : ¬ HasKuratowski G)
    (hAvoid : ∀ S : Finset (Fin n), S.card ≤ 2 → HasCycleAvoid G S)
    (hmin : ∀ v : Fin n, 3 ≤ (G.neighborFinset v).card) : False := by
  -- Helper: check disjointness of small edge Finsets via k4Edge_ne_of_not_mem:
  -- Case 1: ∃ a b, H.HasT4 a b
  by_cases hExT4 : ∃ a b : Fin 4, H.HasT4 a b
  · obtain ⟨a, b, hab, c, d, hca, hcb, hda, hdb, hcd, r, hr, x, hxI, hatt⟩ := hExT4
    have hac : a ≠ c := hca.symm
    have had : a ≠ d := hda.symm
    have hbc : b ≠ c := hcb.symm
    have hbd : b ≠ d := hdb.symm
    have h4 := fin4_cases_four hcd hca hcb hda hdb hab
    have hT_disj : Disjoint (H.comp r hr) H.verts := H.comp_disj_verts r hr
    have hcyc_cd := H.cycle_T4_cd hcd hatt
    have hcyc_ac := H.cycle_T4_link2 hab hca hcb hda hdb hxI hatt hac (Or.inl rfl) (Or.inl rfl)
    have hcyc_ad := H.cycle_T4_link2 hab hca hcb hda hdb hxI hatt had (Or.inl rfl) (Or.inr rfl)
    have hcyc_bc := H.cycle_T4_link2 hab hca hcb hda hdb hxI hatt hbc (Or.inr rfl) (Or.inl rfl)
    have hcyc_bd := H.cycle_T4_link2 hab hca hcb hda hdb hxI hatt hbd (Or.inr rfl) (Or.inr rfl)
    have hnoT1 : ¬ H.HasT1 a b := fun hT1 =>
      H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) hT_disj
        (by simp [Finset.disjoint_left, hac, had, hbc, hbd])
        (by simp [Finset.disjoint_left, k4Edge_ne_of_not_mem hab hcd (Or.inl ⟨hac, had⟩)])
        (Finset.disjoint_empty_left _) (H.cycle_T1 hab hT1) hcyc_cd
    have hnoT3_aux : ∀ u : Fin 4, u ≠ a → u ≠ b → ¬ H.HasT3 u a b := by
      rintro u hua hub ⟨_, _, _, r', hr', hatt'⟩
      have hne_att : H.att r' hr' ≠ H.att r hr := by
        intro hEq
        have hx_in : x ∈ H.att r' hr' := by rw [hEq, hatt]; simp
        rw [hatt'] at hx_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
        rcases hx_in with h1 | h2 | h3
        · exact H.int_disj_branch a b hab hxI u h1
        · exact H.int_disj_branch a b hab hxI a h2
        · exact H.int_disj_branch a b hab hxI b h3
      exact H.no_disjoint_footprints hNo2 (H.comp_disj_verts r' hr') hT_disj
        (by simp [Finset.disjoint_left, hac, had, hbc, hbd])
        (by simp [Finset.disjoint_left, k4Edge_ne_of_not_mem hab hcd (Or.inl ⟨hac, had⟩)])
        (H.comp_disjoint_of_att_ne hr' hr hne_att)
        (H.cycle_T3_short hatt' hab (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))) hcyc_cd
    have hnoT4_other : ∀ p q : Fin 4, ∀ hpq : p ≠ q, k4Edge p q hpq ≠ k4Edge a b hab → ¬ H.HasT4 p q := by
      rintro p q hpq hne ⟨_, p', q', hp'p, hp'q, hq'p, hq'q, hp'q', r', hr', y, hyI, hatt'⟩
      have hne_att : H.att r' hr' ≠ H.att r hr := by
        intro hEq
        have hx_in : x ∈ H.att r' hr' := by rw [hEq, hatt]; simp
        rw [hatt'] at hx_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
        rcases hx_in with rfl | h2 | h3
        · exact Finset.disjoint_left.mp (H.int_disj hab hpq hne.symm) hxI hyI
        · exact H.int_disj_branch a b hab hxI p' h2
        · exact H.int_disj_branch a b hab hxI q' h3
      have hdisj_comp := H.comp_disjoint_of_att_ne hr' hr hne_att
      have hcyc' := H.cycle_T4_cd hp'q' hatt'
      -- Match {p', q'} against the 6 pairs of {a, b, c, d}:
      have hdisj_of : ∀ (s t : Fin 4) (hst : s ≠ t)
          (hsu : s ≠ p') (hsv : s ≠ q') (htu : t ≠ p') (htv : t ≠ q')
          (hs : s = a ∨ s = b) (ht : t = c ∨ t = d), False := by
        intro s t hst hsu hsv htu htv hs ht
        have he_ne1 : k4Edge p' q' hp'q' ≠ k4Edge a b hab := by
          intro hEq
          have hu_ab : p' = a ∨ p' = b := by
            rcases (k4Edge_eq_iff hp'q' hab).mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl h1
            · exact Or.inr h1
          have hv_ab : q' = a ∨ q' = b := by
            rcases (k4Edge_eq_iff hp'q' hab).mp hEq with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact Or.inr h2
            · exact Or.inl h2
          rcases hs with hs_eq | hs_eq <;> subst s
          · rcases hu_ab with h1 | h1; exact hsu h1.symm; rcases hv_ab with h2 | h2; exact hsv h2.symm; exact hp'q' (h1.trans h2.symm)
          · rcases hu_ab with h1 | h1; rcases hv_ab with h2 | h2; exact hp'q' (h1.trans h2.symm); exact hsv h2.symm; exact hsu h1.symm
        have he_ne2 : k4Edge p' q' hp'q' ≠ k4Edge s t hst :=
          k4Edge_ne_of_not_mem hp'q' hst (Or.inl ⟨hsu.symm, htu.symm⟩)
        exact H.no_disjoint_footprints hNo2 (H.comp_disj_verts r' hr') hT_disj
          (by simp [Finset.disjoint_left, hsu.symm, hsv.symm, htu.symm, htv.symm])
          (by simp [Finset.disjoint_left, he_ne1, he_ne2])
          hdisj_comp hcyc' (H.cycle_T4_link2 hab hca hcb hda hdb hxI hatt hst hs ht)
      rcases h4 p' with hp' | hp' | hp' | hp' <;> rcases h4 q' with hq' | hq' | hq' | hq'
      all_goals subst p'; subst q'
      · exact hp'q' rfl
      · -- {p', q'} = {c, d} ⇒ {p, q} = {a, b}, contradicting hne!
        have hp_ab : p = a ∨ p = b := by
          rcases h4 p with hp | hp | hp | hp <;> subst p
          · exact absurd rfl hp'p.symm
          · exact absurd rfl hq'p.symm
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hq_ab : q = a ∨ q = b := by
          rcases h4 q with hq | hq | hq | hq <;> subst q
          · exact absurd rfl hp'q.symm
          · exact absurd rfl hq'q.symm
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hp_ab with hp | hp <;> rcases hq_ab with hq | hq <;> (subst p; subst q)
        · exact hpq rfl
        · exact hne rfl
        · exact hne (k4Edge_symm a b hab)
        · exact hpq rfl
      · exact hdisj_of b d hbd hbc hab.symm hcd.symm hda (Or.inr rfl) (Or.inr rfl)
      · exact hdisj_of a d had hac hab hcd.symm hdb (Or.inl rfl) (Or.inr rfl)
      · -- {p', q'} = {d, c} ⇒ {p, q} = {a, b}, contradicting hne!
        have hp_ab : p = a ∨ p = b := by
          rcases h4 p with hp | hp | hp | hp <;> subst p
          · exact absurd rfl hq'p.symm
          · exact absurd rfl hp'p.symm
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hq_ab : q = a ∨ q = b := by
          rcases h4 q with hq | hq | hq | hq <;> subst q
          · exact absurd rfl hq'q.symm
          · exact absurd rfl hp'q.symm
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hp_ab with hp | hp <;> rcases hq_ab with hq | hq <;> (subst p; subst q)
        · exact hpq rfl
        · exact hne rfl
        · exact hne (k4Edge_symm a b hab)
        · exact hpq rfl
      · exact hp'q' rfl
      · exact hdisj_of b c hbc hbd hab.symm hcd hca (Or.inr rfl) (Or.inl rfl)
      · exact hdisj_of a c hac had hab hcd hcb (Or.inl rfl) (Or.inl rfl)
      · exact hdisj_of b d hbd hab.symm hbc hda hcd.symm (Or.inr rfl) (Or.inr rfl)
      · exact hdisj_of b c hbc hab.symm hbd hca hcd (Or.inr rfl) (Or.inl rfl)
      · exact hp'q' rfl
      · exact H.no_disjoint_footprints hNo2 (H.comp_disj_verts r' hr') hT_disj
          (by simp [Finset.disjoint_left, hac, had, hbc, hbd])
          (by simp [Finset.disjoint_left, k4Edge_ne_of_not_mem hab hcd (Or.inl ⟨hac, had⟩)])
          hdisj_comp hcyc' hcyc_cd
      · exact hdisj_of a d had hab hac hdb hcd.symm (Or.inl rfl) (Or.inr rfl)
      · exact hdisj_of a c hac hab had hcb hcd (Or.inl rfl) (Or.inl rfl)
      · exact H.no_disjoint_footprints hNo2 (H.comp_disj_verts r' hr') hT_disj
          (by simp [Finset.disjoint_left, hac, had, hbc, hbd])
          (by simp [Finset.disjoint_left, k4Edge_ne_of_not_mem hab.symm hcd (Or.inl ⟨hbc, hbd⟩)])
          hdisj_comp hcyc' hcyc_cd
      · exact hp'q' rfl
    have hnoT2_other : ∀ p q w : Fin 4, ∀ hpq : p ≠ q, (w = a ∨ w = b) →
        k4Edge p q hpq ≠ k4Edge c d hcd → ¬ H.HasT2 p q w := by
      intro p q w hpq hw hne hT2
      have ⟨_, hwp, hwq, _, _, _⟩ := hT2
      -- One of p, q is in {a, b}!
      have hpq_ab : (p = a ∨ p = b) ∨ (q = a ∨ q = b) := by
        by_contra hnone
        push Not at hnone
        have hp_cd : p = c ∨ p = d := by
          rcases h4 p with hp | hp | hp | hp <;> subst p
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hnone.1.1
          · exact absurd rfl hnone.1.2
        have hq_cd : q = c ∨ q = d := by
          rcases h4 q with hq | hq | hq | hq <;> subst q
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hnone.2.1
          · exact absurd rfl hnone.2.2
        rcases hp_cd with hp | hp <;> rcases hq_cd with hq | hq <;> (subst p; subst q)
        · exact hpq rfl
        · exact hne rfl
        · exact hne (k4Edge_symm c d hcd)
        · exact hpq rfl
      -- Use that endpoint u ∈ {a, b} to build cycle_T2 with footprint {u, w} ⊆ {a, b}, {pq, uw}, ∅, disjoint from {c, d}, {cd}, T!
      have kill_u : ∀ (u v : Fin 4) (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v),
          (u = a ∨ u = b) → H.HasT2 u v w → k4Edge u v huv ≠ k4Edge c d hcd → False := by
        intro u v huv hwu hwv hu hT2' hne'
        have hu_nc : u ≠ c := by rcases hu with hu_eq | hu_eq <;> subst u; exact hac; exact hbc
        have hu_nd : u ≠ d := by rcases hu with hu_eq | hu_eq <;> subst u; exact had; exact hbd
        have hw_nc : w ≠ c := by rcases hw with hw_eq | hw_eq; rw [hw_eq]; exact hac; rw [hw_eq]; exact hbc
        have hw_nd : w ≠ d := by rcases hw with hw_eq | hw_eq; rw [hw_eq]; exact had; rw [hw_eq]; exact hbd
        exact H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) hT_disj
          (by simp [Finset.disjoint_left, hu_nc, hu_nd, hw_nc, hw_nd])
          (by simp [Finset.disjoint_left, hne', k4Edge_ne_of_not_mem hwu.symm hcd (Or.inl ⟨hu_nc, hu_nd⟩)])
          (Finset.disjoint_empty_left _)
          (H.cycle_T2_left huv hwu.symm hwv.symm hT2') hcyc_cd
      rcases hpq_ab with hp_ab | hq_ab
      · exact kill_u p q hpq hwp hwq hp_ab hT2 hne
      · exact kill_u q p hpq.symm hwq hwp hq_ab (H.hasT2_symm hT2) (by rwa [k4Edge_symm p q hpq])
    have hnoT2_cd_a : ¬ H.HasT2 c d a := fun hT2 =>
      H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) hT_disj
        (by simp [Finset.disjoint_left, hca, hda, hcb, hdb, hcd.symm, hab, hab.symm, hac, had, hbc, hbd])
        (by simp [Finset.disjoint_left,
            k4Edge_ne_of_not_mem hcd hab (Or.inl ⟨hca, hcb⟩),
            k4Edge_ne_of_not_mem hcd hbc (Or.inr ⟨hdb, hcd.symm⟩),
            k4Edge_ne_of_not_mem hda hab (Or.inl ⟨hda, hdb⟩),
            k4Edge_ne_of_not_mem hda hbc (Or.inl ⟨hdb, hcd.symm⟩)])
        (Finset.disjoint_empty_left _)
        (H.cycle_T2_right hcd hca had.symm hT2) hcyc_bc
    have hnoT2_cd_b : ¬ H.HasT2 c d b := fun hT2 =>
      H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) hT_disj
        (by simp [Finset.disjoint_left, hca, hda, hcb, hdb, hcd.symm, hab.symm, hac, had, hbc, hbd])
        (by simp [Finset.disjoint_left,
            k4Edge_ne_of_not_mem hcd hab (Or.inl ⟨hca, hcb⟩),
            k4Edge_ne_of_not_mem hcd hac (Or.inr ⟨hda, hcd.symm⟩),
            k4Edge_ne_of_not_mem hdb hab (Or.inl ⟨hda, hdb⟩),
            k4Edge_ne_of_not_mem hdb hac (Or.inl ⟨hda, hcd.symm⟩)])
        (Finset.disjoint_empty_left _)
        (H.cycle_T2_right hcd hcb hdb hT2) hcyc_ac
    exact H.no_cycle_avoid_pair hNo2 hNoK hAvoid hmin hcd hca hcb hda hdb hab
      hnoT1 (hnoT3_aux c hca hcb) (hnoT3_aux d hda hdb) hnoT4_other hnoT2_other
      (fun ⟨_, _, _, x1, hx1, _, _, _, ha1, _⟩ => hnoT2_cd_a ⟨hcd, hac, had, x1, hx1, ha1⟩)
      (fun ⟨_, _, _, x1, hx1, _, _, _, ha1, _⟩ => hnoT2_cd_b ⟨hcd, hbc, hbd, x1, hx1, ha1⟩)
      (fun ⟨h1, _⟩ => hnoT2_cd_a h1)
      (hAvoid {H.φ c, H.φ d} Finset.card_le_two)
  -- Case 2: No T4, ∃ a b c, H.HasT3 a b c
  by_cases hExT3 : ∃ a b c : Fin 4, H.HasT3 a b c
  · obtain ⟨a, b, c, hab, hbc, hac, r, hr, hatt⟩ := hExT3
    obtain ⟨d, hda, hdb, hdc⟩ := fin4_other_one hab hac hbc
    have had : a ≠ d := hda.symm
    have hbd : b ≠ d := hdb.symm
    have hcd : c ≠ d := hdc.symm
    have h4 := fin4_cases_four hab hac had hbc hbd hcd
    have hT_disj : Disjoint (H.comp r hr) H.verts := H.comp_disj_verts r hr
    have hcyc_ab := H.cycle_T3_short hatt hab (Or.inl rfl) (Or.inr (Or.inl rfl))
    have hcyc_ac := H.cycle_T3_short hatt hac (Or.inl rfl) (Or.inr (Or.inr rfl))
    have hcyc_bc := H.cycle_T3_short hatt hbc (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    have hcyc_abd := H.cycle_T3_tri hatt hab had hbd (Or.inl rfl) (Or.inr (Or.inl rfl))
    have hnoT1 : ¬ H.HasT1 c d := fun hT1 =>
      H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) hT_disj
        (by simp [Finset.disjoint_left, hac.symm, hbc.symm, hda, hdb])
        (by simp [Finset.disjoint_left, k4Edge_ne_of_not_mem hcd hab (Or.inl ⟨hac.symm, hbc.symm⟩)])
        (Finset.disjoint_empty_left _) (H.cycle_T1 hcd hT1) hcyc_ab
    have hnoT3_a : ¬ H.HasT3 a c d := by
      rintro ⟨_, _, _, r', hr', hatt'⟩
      have hne_att : H.att r' hr' ≠ H.att r hr := by
        intro hEq
        have hd_in : H.φ d ∈ H.att r hr := by rw [← hEq, hatt']; simp
        rw [hatt] at hd_in; simp only [Finset.mem_insert, Finset.mem_singleton, H.φ.injective.eq_iff] at hd_in
        rcases hd_in with h1 | h2 | h3; exact hda h1; exact hdb h2; exact hdc h3
      exact H.no_disjoint_footprints hNo2 (H.comp_disj_verts r' hr') hT_disj
        (by simp [Finset.disjoint_left, hab, hac, hdb, hdc])
        (by simp [Finset.disjoint_left, k4Edge_ne_of_not_mem had hbc (Or.inl ⟨hab, hac⟩)])
        (H.comp_disjoint_of_att_ne hr' hr hne_att)
        (H.cycle_T3_short hatt' had (Or.inl rfl) (Or.inr (Or.inr rfl))) hcyc_bc
    have hnoT3_b : ¬ H.HasT3 b c d := by
      rintro ⟨_, _, _, r', hr', hatt'⟩
      have hne_att : H.att r' hr' ≠ H.att r hr := by
        intro hEq
        have hd_in : H.φ d ∈ H.att r hr := by rw [← hEq, hatt']; simp
        rw [hatt] at hd_in; simp only [Finset.mem_insert, Finset.mem_singleton, H.φ.injective.eq_iff] at hd_in
        rcases hd_in with h1 | h2 | h3; exact hda h1; exact hdb h2; exact hdc h3
      exact H.no_disjoint_footprints hNo2 (H.comp_disj_verts r' hr') hT_disj
        (by simp [Finset.disjoint_left, hab.symm, hbc, hda, hdc])
        (by simp [Finset.disjoint_left, k4Edge_ne_of_not_mem hbd hac (Or.inl ⟨hab.symm, hbc⟩)])
        (H.comp_disjoint_of_att_ne hr' hr hne_att)
        (H.cycle_T3_short hatt' hbd (Or.inl rfl) (Or.inr (Or.inr rfl))) hcyc_ac
    have hnoT2_other : ∀ p q w : Fin 4, ∀ hpq : p ≠ q, (w = c ∨ w = d) →
        k4Edge p q hpq ≠ k4Edge a b hab → ¬ H.HasT2 p q w := by
      intro p q w hpq hw hne hT2
      have ⟨_, hwp, hwq, _, _, _⟩ := hT2
      rcases hw with hw_eq | hw_eq <;> subst w
      · -- w = c: one of p, q is d!
        have hpq_d : p = d ∨ q = d := by
          by_contra hnd; push Not at hnd
          have hp_ab : p = a ∨ p = b := by
            rcases h4 p with hp | hp | hp | hp <;> subst p
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hwp.symm
            · exact absurd rfl hnd.1
          have hq_ab : q = a ∨ q = b := by
            rcases h4 q with hq | hq | hq | hq <;> subst q
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hwq.symm
            · exact absurd rfl hnd.2
          rcases hp_ab with hp | hp <;> rcases hq_ab with hq | hq <;> (subst p; subst q)
          · exact hpq rfl
          · exact hne rfl
          · exact hne (k4Edge_symm a b hab)
          · exact hpq rfl
        rcases hpq_d with hp_d | hq_d
        · subst p
          exact H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) hT_disj
            (by simp [Finset.disjoint_left, hda, hdb, hac.symm, hbc.symm])
            (by simp [Finset.disjoint_left, hne, k4Edge_ne_of_not_mem hdc hab (Or.inl ⟨hda, hdb⟩)])
            (Finset.disjoint_empty_left _) (H.cycle_T2_left hpq hdc hwq.symm hT2) hcyc_ab
        · subst q
          exact H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) hT_disj
            (by simp [Finset.disjoint_left, hda, hdb, hac.symm, hbc.symm])
            (by simp [Finset.disjoint_left, hne, k4Edge_ne_of_not_mem hdc hab (Or.inl ⟨hda, hdb⟩)])
            (Finset.disjoint_empty_left _) (H.cycle_T2_right hpq hwp.symm hdc hT2) hcyc_ab
      · -- w = d: {p, q} is {a, c} or {b, c}!
        have kill_ac : H.HasT2 a c d → False := fun h =>
          H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) hT_disj
            (by simp [Finset.disjoint_left, hab, hac, hdb, hdc])
            (by simp [Finset.disjoint_left,
                k4Edge_ne_of_not_mem hac hbc (Or.inl ⟨hab, hac⟩),
                k4Edge_ne_of_not_mem had hbc (Or.inl ⟨hab, hac⟩)])
            (Finset.disjoint_empty_left _) (H.cycle_T2_left hac had hcd h) hcyc_bc
        have kill_bc : H.HasT2 b c d → False := fun h =>
          H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) hT_disj
            (by simp [Finset.disjoint_left, hab.symm, hbc, hda, hdc])
            (by simp [Finset.disjoint_left,
                k4Edge_ne_of_not_mem hbc hac (Or.inl ⟨hab.symm, hbc⟩),
                k4Edge_ne_of_not_mem hbd hac (Or.inl ⟨hab.symm, hbc⟩)])
            (Finset.disjoint_empty_left _) (H.cycle_T2_left hbc hbd hcd h) hcyc_ac
        rcases h4 p with hp | hp | hp | hp <;> rcases h4 q with hq | hq | hq | hq
        all_goals subst p; subst q
        · exact hpq rfl
        · exact hne rfl
        · exact kill_ac hT2
        · exact hwq rfl
        · exact hne (k4Edge_symm a b hab)
        · exact hpq rfl
        · exact kill_bc hT2
        · exact hwq rfl
        · exact kill_ac (H.hasT2_symm hT2)
        · exact kill_bc (H.hasT2_symm hT2)
        · exact hpq rfl
        · exact hwq rfl
        · exact hwp rfl
        · exact hwp rfl
        · exact hwp rfl
        · exact hpq rfl
    have hnoT2m_c : ¬ H.HasT2m a b c := fun hT2m => by
      obtain ⟨_, u, cyc, hcyc, hsub⟩ := H.cycle_of_T2m hT2m
      exact H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) hT_disj
        (by simp [Finset.disjoint_left, hac.symm, hbc.symm, hcd])
        (by simp [Finset.disjoint_left,
            k4Edge_ne_of_not_mem hab had (Or.inr ⟨hab.symm, hbd⟩),
            k4Edge_ne_of_not_mem hab hbd (Or.inl ⟨hab, had⟩)])
        (Finset.disjoint_empty_left _) ⟨u, cyc, hcyc, hsub⟩ hcyc_abd
    have hnoT2_abd : ¬ H.HasT2 a b d := fun hT2 =>
      H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) hT_disj
        (by simp [Finset.disjoint_left, hab, hac, hdb, hdc])
        (by simp [Finset.disjoint_left,
            k4Edge_ne_of_not_mem hab hbc (Or.inl ⟨hab, hac⟩),
            k4Edge_ne_of_not_mem had hbc (Or.inl ⟨hab, hac⟩)])
        (Finset.disjoint_empty_left _) (H.cycle_T2_left hab had hbd hT2) hcyc_bc
    exact H.no_cycle_avoid_pair hNo2 hNoK hAvoid hmin hab hac had hbc hbd hcd
      hnoT1 hnoT3_a hnoT3_b (fun p q _ _ h => hExT4 ⟨p, q, h⟩) hnoT2_other hnoT2m_c
      (fun ⟨_, _, _, x1, hx1, _, _, _, ha1, _⟩ => hnoT2_abd ⟨hab, hda, hdb, x1, hx1, ha1⟩)
      (fun ⟨_, h2⟩ => hnoT2_abd h2)
      (hAvoid {H.φ a, H.φ b} Finset.card_le_two)
  -- Case 3: No T4, no T3, ∃ a b c, H.HasT2m a b c
  by_cases hExT2m : ∃ a b c : Fin 4, H.HasT2m a b c
  · obtain ⟨a, b, c, hT2m⟩ := hExT2m
    have ⟨hab, hca, hcb, x1, hx1, x2, hx2, h12, ha1, ha2⟩ := hT2m
    have hac : a ≠ c := hca.symm
    have hbc : b ≠ c := hcb.symm
    obtain ⟨d, hda, hdb, hdc⟩ := fin4_other_one hab hac hbc
    have had : a ≠ d := hda.symm
    have hbd : b ≠ d := hdb.symm
    have hcd : c ≠ d := hdc.symm
    have h4 := fin4_cases_four hac hab had hcb hcd hbd
    obtain ⟨_, u0, cyc0, hcyc0, hsub0⟩ := H.cycle_of_T2m hT2m
    have hcyc_t2m : ∃ u, ∃ cyc : G.Walk u u, cyc.IsCycle ∧
        ∀ v ∈ cyc.support, v ∈ H.footprint {c} {k4Edge a b hab} ∅ := ⟨u0, cyc0, hcyc0, hsub0⟩
    have hnoT1 : ¬ H.HasT1 b d := fun hT1 =>
      H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
        (by simp [Finset.disjoint_left, hbc, hdc])
        (by simp [Finset.disjoint_left, k4Edge_ne_of_not_mem hbd hab (Or.inr ⟨hda, hdb⟩)])
        (Finset.disjoint_empty_left _) (H.cycle_T1 hbd hT1) hcyc_t2m
    have hnoT2_other : ∀ p q w : Fin 4, ∀ hpq : p ≠ q, (w = b ∨ w = d) →
        k4Edge p q hpq ≠ k4Edge a c hac → ¬ H.HasT2 p q w := by
      intro p q w hpq hw hne hT2
      have ⟨_, hwp, hwq, _, _, _⟩ := hT2
      rcases hw with hw_eq | hw_eq <;> subst w
      · -- w = b: {p, q} is {a, d} or {c, d} (so d ∈ {p, q})
        have hpq_d : p = d ∨ q = d := by
          by_contra hnd; push Not at hnd
          have hp_ac : p = a ∨ p = c := by
            rcases h4 p with hp | hp | hp | hp <;> subst p
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hwp.symm
            · exact absurd rfl hnd.1
          have hq_ac : q = a ∨ q = c := by
            rcases h4 q with hq | hq | hq | hq <;> subst q
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hwq.symm
            · exact absurd rfl hnd.2
          rcases hp_ac with hp | hp <;> rcases hq_ac with hq | hq <;> (subst p; subst q)
          · exact hpq rfl
          · exact hne rfl
          · exact hne (k4Edge_symm a c hac)
          · exact hpq rfl
        have hne_ab : k4Edge p q hpq ≠ k4Edge a b hab :=
          k4Edge_ne_of_not_mem hpq hab (by rcases hpq_d with hp_d | hq_d; subst p; exact Or.inl ⟨hda, hdb⟩; subst q; exact Or.inr ⟨hda, hdb⟩)
        rcases hpq_d with hp_d | hq_d
        · subst p
          exact H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
            (by simp [Finset.disjoint_left, hdc, hbc])
            (by simp [Finset.disjoint_left, hne_ab, k4Edge_ne_of_not_mem hdb hab (Or.inl ⟨hda, hdb⟩)])
            (Finset.disjoint_empty_left _) (H.cycle_T2_left hpq hdb hwq.symm hT2) hcyc_t2m
        · subst q
          exact H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
            (by simp [Finset.disjoint_left, hdc, hbc])
            (by simp [Finset.disjoint_left, hne_ab, k4Edge_ne_of_not_mem hdb hab (Or.inl ⟨hda, hdb⟩)])
            (Finset.disjoint_empty_left _) (H.cycle_T2_right hpq hwp.symm hdb hT2) hcyc_t2m
      · -- w = d: {p, q} is {b, c} or {a, b}!
        have kill_bc : H.HasT2 b c d → False := fun h =>
          H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
            (by simp [Finset.disjoint_left, hbc, hdc])
            (by simp [Finset.disjoint_left,
                k4Edge_ne_of_not_mem hbc hab (Or.inr ⟨hca, hcb⟩),
                k4Edge_ne_of_not_mem hbd hab (Or.inr ⟨hda, hdb⟩)])
            (Finset.disjoint_empty_left _) (H.cycle_T2_left hbc hbd hcd h) hcyc_t2m
        have kill_ab : H.HasT2 a b d → False := fun ⟨_, _, _, y', hy', hy'd⟩ => by
          by_cases h1 : x1 = y'
          · exact H.no_split_link2 hNo2 hab hac had hbc hbd hcd hx2 hy' (h1 ▸ h12.symm) ha2 (H.hAvoidPath_edge hy'd)
          · exact H.no_split_link2 hNo2 hab hac had hbc hbd hcd hx1 hy' h1 ha1 (H.hAvoidPath_edge hy'd)
        rcases h4 p with hp | hp | hp | hp <;> rcases h4 q with hq | hq | hq | hq
        all_goals subst p; subst q
        · exact hpq rfl
        · exact hne rfl
        · exact kill_ab hT2
        · exact hwq rfl
        · exact hne (k4Edge_symm a c hac)
        · exact hpq rfl
        · exact kill_bc (H.hasT2_symm hT2)
        · exact hwq rfl
        · exact kill_ab (H.hasT2_symm hT2)
        · exact kill_bc hT2
        · exact hpq rfl
        · exact hwq rfl
        · exact hwp rfl
        · exact hwp rfl
        · exact hwp rfl
        · exact hpq rfl
    have hnoT2m_b : ¬ H.HasT2m a c b := fun h => by
      obtain ⟨_, u, cyc, hcyc, hsub⟩ := H.cycle_of_T2m h
      exact H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
        (by simp [Finset.disjoint_left, hbc])
        (by simp [Finset.disjoint_left, k4Edge_ne_of_not_mem hac hab (Or.inr ⟨hca, hcb⟩)])
        (Finset.disjoint_empty_left _) ⟨u, cyc, hcyc, hsub⟩ hcyc_t2m
    have hnoT2_acd : ¬ H.HasT2 a c d := fun h =>
      H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
        (by simp [Finset.disjoint_left, hac, hdc])
        (by simp [Finset.disjoint_left,
            k4Edge_ne_of_not_mem hac hab (Or.inr ⟨hca, hcb⟩),
            k4Edge_ne_of_not_mem had hab (Or.inr ⟨hda, hdb⟩)])
        (Finset.disjoint_empty_left _) (H.cycle_T2_left hac had hcd h) hcyc_t2m
    exact H.no_cycle_avoid_pair hNo2 hNoK hAvoid hmin hac hab had hcb hcd hbd
      hnoT1 (fun h => hExT3 ⟨a, b, d, h⟩) (fun h => hExT3 ⟨c, b, d, h⟩)
      (fun p q _ _ h => hExT4 ⟨p, q, h⟩) hnoT2_other hnoT2m_b
      (fun ⟨_, _, _, x', hx', _, _, _, ha', _⟩ => hnoT2_acd ⟨hac, hda, hdc, x', hx', ha'⟩)
      (fun ⟨_, h2⟩ => hnoT2_acd h2)
      (hAvoid {H.φ a, H.φ c} Finset.card_le_two)
  -- Case 4a: No T4, no T3, no T2m, ∃ double-target T2: HasT2 a b c ∧ HasT2 a b d
  by_cases hExDbl : ∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      H.HasT2 a b c ∧ H.HasT2 a b d
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hT2c, hT2d⟩ := hExDbl
    have h4 := fin4_cases_four hcd hac.symm hbc.symm had.symm hbd.symm hab
    have hnoT1 : ¬ H.HasT1 a b := fun hT1 =>
      H.no_k5_triple hNo2 hNoK hab hac had hbc hbd hcd hT1 hT2c hT2d
    have hnoT2_other : ∀ p q w : Fin 4, ∀ hpq : p ≠ q, (w = a ∨ w = b) →
        k4Edge p q hpq ≠ k4Edge c d hcd → ¬ H.HasT2 p q w := by
      intro p q w hpq hw hne hT2
      have ⟨_, hwp, hwq, _, _, _⟩ := hT2
      -- 4 possible (p, q, w) up to symmetry: (b, c, a), (b, d, a), (a, c, b), (a, d, b)
      have kill_bca : H.HasT2 b c a → False := fun h =>
        H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
          (by simp [Finset.disjoint_left, hbc.symm, hcd, hab, had])
          (by simp [Finset.disjoint_left,
              k4Edge_ne_of_not_mem hbc hab (Or.inr ⟨hac.symm, hbc.symm⟩),
              k4Edge_ne_of_not_mem hbc hbd (Or.inr ⟨hbc.symm, hcd⟩),
              k4Edge_ne_of_not_mem hac.symm hab (Or.inl ⟨hac.symm, hbc.symm⟩),
              k4Edge_ne_of_not_mem hac.symm hbd (Or.inl ⟨hbc.symm, hcd⟩)])
          (Finset.disjoint_empty_left _) (H.cycle_T2_right hbc hab.symm hac.symm h) (H.cycle_T2_right hab had hbd hT2d)
      have kill_bda : H.HasT2 b d a → False := fun h =>
        H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
          (by simp [Finset.disjoint_left, hbd.symm, hcd.symm, hab, hac])
          (by simp [Finset.disjoint_left,
              k4Edge_ne_of_not_mem hbd hab (Or.inr ⟨had.symm, hbd.symm⟩),
              k4Edge_ne_of_not_mem hbd hbc (Or.inr ⟨hbd.symm, hcd.symm⟩),
              k4Edge_ne_of_not_mem had.symm hab (Or.inl ⟨had.symm, hbd.symm⟩),
              k4Edge_ne_of_not_mem had.symm hbc (Or.inl ⟨hbd.symm, hcd.symm⟩)])
          (Finset.disjoint_empty_left _) (H.cycle_T2_right hbd hab.symm had.symm h) (H.cycle_T2_right hab hac hbc hT2c)
      have kill_acb : H.HasT2 a c b → False := fun h =>
        H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
          (by simp [Finset.disjoint_left, hac.symm, hcd, hab.symm, hbd])
          (by simp [Finset.disjoint_left,
              k4Edge_ne_of_not_mem hac hab (Or.inr ⟨hac.symm, hbc.symm⟩),
              k4Edge_ne_of_not_mem hac had (Or.inr ⟨hac.symm, hcd⟩),
              k4Edge_ne_of_not_mem hbc.symm hab (Or.inl ⟨hac.symm, hbc.symm⟩),
              k4Edge_ne_of_not_mem hbc.symm had (Or.inl ⟨hac.symm, hcd⟩)])
          (Finset.disjoint_empty_left _) (H.cycle_T2_right hac hab hbc.symm h) (H.cycle_T2_left hab had hbd hT2d)
      have kill_adb : H.HasT2 a d b → False := fun h =>
        H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
          (by simp [Finset.disjoint_left, had.symm, hcd.symm, hab.symm, hbc])
          (by simp [Finset.disjoint_left,
              k4Edge_ne_of_not_mem had hab (Or.inr ⟨had.symm, hbd.symm⟩),
              k4Edge_ne_of_not_mem had hac (Or.inr ⟨had.symm, hcd.symm⟩),
              k4Edge_ne_of_not_mem hbd.symm hab (Or.inl ⟨had.symm, hbd.symm⟩),
              k4Edge_ne_of_not_mem hbd.symm hac (Or.inl ⟨had.symm, hcd.symm⟩)])
          (Finset.disjoint_empty_left _) (H.cycle_T2_right had hab hbd.symm h) (H.cycle_T2_left hab hac hbc hT2c)
      rcases hw with hw_eq | hw_eq <;> subst w
      · rcases h4 p with hp | hp | hp | hp <;> rcases h4 q with hq | hq | hq | hq
        all_goals subst p; subst q
        · exact hpq rfl
        · exact hne rfl
        · exact hwq rfl
        · exact kill_bca (H.hasT2_symm hT2)
        · exact hne (k4Edge_symm c d hcd)
        · exact hpq rfl
        · exact hwq rfl
        · exact kill_bda (H.hasT2_symm hT2)
        · exact hwp rfl
        · exact hwp rfl
        · exact hpq rfl
        · exact hwp rfl
        · exact kill_bca hT2
        · exact kill_bda hT2
        · exact hwq rfl
        · exact hpq rfl
      · rcases h4 p with hp | hp | hp | hp <;> rcases h4 q with hq | hq | hq | hq
        all_goals subst p; subst q
        · exact hpq rfl
        · exact hne rfl
        · exact kill_acb (H.hasT2_symm hT2)
        · exact hwq rfl
        · exact hne (k4Edge_symm c d hcd)
        · exact hpq rfl
        · exact kill_adb (H.hasT2_symm hT2)
        · exact hwq rfl
        · exact kill_acb hT2
        · exact kill_adb hT2
        · exact hpq rfl
        · exact hwq rfl
        · exact hwp rfl
        · exact hwp rfl
        · exact hwp rfl
        · exact hpq rfl
    have hnoT2_cda : ¬ H.HasT2 c d a := fun h =>
      H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
        (by simp [Finset.disjoint_left, hbd.symm, hcd.symm, hab, hac])
        (by simp [Finset.disjoint_left,
            k4Edge_ne_of_not_mem hcd hab (Or.inl ⟨hac.symm, hbc.symm⟩),
            k4Edge_ne_of_not_mem hcd hbc (Or.inr ⟨hbd.symm, hcd.symm⟩),
            k4Edge_ne_of_not_mem had.symm hab (Or.inl ⟨had.symm, hbd.symm⟩),
            k4Edge_ne_of_not_mem had.symm hbc (Or.inl ⟨hbd.symm, hcd.symm⟩)])
        (Finset.disjoint_empty_left _) (H.cycle_T2_right hcd hac.symm had.symm h) (H.cycle_T2_right hab hac hbc hT2c)
    exact H.no_cycle_avoid_pair hNo2 hNoK hAvoid hmin hcd hac.symm hbc.symm had.symm hbd.symm hab
      hnoT1 (fun h => hExT3 ⟨c, a, b, h⟩) (fun h => hExT3 ⟨d, a, b, h⟩)
      (fun p q _ _ h => hExT4 ⟨p, q, h⟩) hnoT2_other
      (fun h => hExT2m ⟨c, d, a, h⟩) (fun h => hExT2m ⟨c, d, b, h⟩)
      (fun ⟨h1, _⟩ => hnoT2_cda h1)
      (hAvoid {H.φ c, H.φ d} Finset.card_le_two)
  -- Case 4b-i: No T4, no T3, no T2m, no double-target T2, ∃ a b c, H.HasT2 a b c
  by_cases hExT2 : ∃ a b c : Fin 4, H.HasT2 a b c
  · obtain ⟨a, b, c, hT2⟩ := hExT2
    have ⟨hab, hca, hcb, _, _, _⟩ := hT2
    have hac : a ≠ c := hca.symm
    have hbc : b ≠ c := hcb.symm
    obtain ⟨d, hda, hdb, hdc⟩ := fin4_other_one hab hac hbc
    have had : a ≠ d := hda.symm
    have hbd : b ≠ d := hdb.symm
    have hcd : c ≠ d := hdc.symm
    have h4 := fin4_cases_four hac hab had hcb hcd hbd
    have hcyc_ac := H.cycle_T2_left hab hac hbc hT2
    have hnoT1 : ¬ H.HasT1 b d := fun hT1 =>
      H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
        (by simp [Finset.disjoint_left, hab.symm, hbc, hda, hdc])
        (by simp [Finset.disjoint_left,
            k4Edge_ne_of_not_mem hbd hab (Or.inr ⟨hda, hdb⟩),
            k4Edge_ne_of_not_mem hbd hac (Or.inl ⟨hab.symm, hbc⟩)])
        (Finset.disjoint_empty_left _) (H.cycle_T1 hbd hT1) hcyc_ac
    have hnoT2_other : ∀ p q w : Fin 4, ∀ hpq : p ≠ q, (w = b ∨ w = d) →
        k4Edge p q hpq ≠ k4Edge a c hac → ¬ H.HasT2 p q w := by
      intro p q w hpq hw hne hT2'
      have ⟨_, hwp, hwq, _, _, _⟩ := hT2'
      rcases hw with hw_eq | hw_eq <;> subst w
      · -- w = b: {p, q} is {a, d} or {c, d}
        have hpq_d : p = d ∨ q = d := by
          by_contra hnd; push Not at hnd
          have hp_ac : p = a ∨ p = c := by
            rcases h4 p with hp | hp | hp | hp <;> subst p
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hwp.symm
            · exact absurd rfl hnd.1
          have hq_ac : q = a ∨ q = c := by
            rcases h4 q with hq | hq | hq | hq <;> subst q
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hwq.symm
            · exact absurd rfl hnd.2
          rcases hp_ac with hp | hp <;> rcases hq_ac with hq | hq <;> (subst p; subst q)
          · exact hpq rfl
          · exact hne rfl
          · exact hne (k4Edge_symm a c hac)
          · exact hpq rfl
        have hne_ab : k4Edge p q hpq ≠ k4Edge a b hab :=
          k4Edge_ne_of_not_mem hpq hab (by rcases hpq_d with hp_d | hq_d; subst p; exact Or.inl ⟨hda, hdb⟩; subst q; exact Or.inr ⟨hda, hdb⟩)
        rcases hpq_d with hp_d | hq_d
        · subst p
          exact H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
            (by simp [Finset.disjoint_left, hda, hdc, hab.symm, hbc])
            (by simp [Finset.disjoint_left, hne_ab, hne,
                k4Edge_ne_of_not_mem hdb hab (Or.inl ⟨hda, hdb⟩),
                k4Edge_ne_of_not_mem hdb hac (Or.inl ⟨hda, hdc⟩)])
            (Finset.disjoint_empty_left _) (H.cycle_T2_left hpq hdb hwq.symm hT2') hcyc_ac
        · subst q
          exact H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
            (by simp [Finset.disjoint_left, hda, hdc, hab.symm, hbc])
            (by simp [Finset.disjoint_left, hne_ab, hne,
                k4Edge_ne_of_not_mem hdb hab (Or.inl ⟨hda, hdb⟩),
                k4Edge_ne_of_not_mem hdb hac (Or.inl ⟨hda, hdc⟩)])
            (Finset.disjoint_empty_left _) (H.cycle_T2_right hpq hwp.symm hdb hT2') hcyc_ac
      · -- w = d: {p, q} is {b, c} or {a, b}
        have kill_bc : H.HasT2 b c d → False := fun h =>
          H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
            (by simp [Finset.disjoint_left, hab.symm, hbc, hda, hdc])
            (by simp [Finset.disjoint_left,
                k4Edge_ne_of_not_mem hbc hab (Or.inr ⟨hca, hcb⟩),
                k4Edge_ne_of_not_mem hbc hac (Or.inl ⟨hab.symm, hbc⟩),
                k4Edge_ne_of_not_mem hbd hab (Or.inr ⟨hda, hdb⟩),
                k4Edge_ne_of_not_mem hbd hac (Or.inl ⟨hab.symm, hbc⟩)])
            (Finset.disjoint_empty_left _) (H.cycle_T2_left hbc hbd hcd h) hcyc_ac
        rcases h4 p with hp | hp | hp | hp <;> rcases h4 q with hq | hq | hq | hq
        all_goals subst p; subst q
        · exact hpq rfl
        · exact hne rfl
        · exact hExDbl ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hT2, hT2'⟩
        · exact hwq rfl
        · exact hne (k4Edge_symm a c hac)
        · exact hpq rfl
        · exact kill_bc (H.hasT2_symm hT2')
        · exact hwq rfl
        · exact hExDbl ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hT2, H.hasT2_symm hT2'⟩
        · exact kill_bc hT2'
        · exact hpq rfl
        · exact hwq rfl
        · exact hwp rfl
        · exact hwp rfl
        · exact hwp rfl
        · exact hpq rfl
    exact H.no_cycle_avoid_pair hNo2 hNoK hAvoid hmin hac hab had hcb hcd hbd
      hnoT1 (fun h => hExT3 ⟨a, b, d, h⟩) (fun h => hExT3 ⟨c, b, d, h⟩)
      (fun p q _ _ h => hExT4 ⟨p, q, h⟩) hnoT2_other
      (fun h => hExT2m ⟨a, c, b, h⟩) (fun h => hExT2m ⟨a, c, d, h⟩)
      (fun ⟨h1, h2⟩ => hExDbl ⟨a, c, b, d, hac, hab, had, hcb, hcd, hbd, h1, h2⟩)
      (hAvoid {H.φ a, H.φ c} Finset.card_le_two)
  -- Case 4b-ii: No T4, no T3, no T2m, no T2
  by_cases hExT1 : ∃ a b : Fin 4, H.HasT1 a b
  · obtain ⟨a, b, hT1⟩ := hExT1
    have ⟨hab, _, _⟩ := hT1
    obtain ⟨c, d, hca, hcb, hda, hdb, hcd⟩ := fin4_other_two hab
    have hnoT1_cd : ¬ H.HasT1 c d := fun hT1' =>
      H.no_disjoint_footprints hNo2 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
        (by simp [Finset.disjoint_left, hca, hcb, hda, hdb])
        (by simp [Finset.disjoint_left, k4Edge_ne_of_not_mem hcd hab (Or.inl ⟨hca, hcb⟩)])
        (Finset.disjoint_empty_left _) (H.cycle_T1 hcd hT1') (H.cycle_T1 hab hT1)
    exact H.no_cycle_avoid_pair hNo2 hNoK hAvoid hmin hab hca.symm hda.symm hcb.symm hdb.symm hcd
      hnoT1_cd (fun h => hExT3 ⟨a, c, d, h⟩) (fun h => hExT3 ⟨b, c, d, h⟩)
      (fun p q _ _ h => hExT4 ⟨p, q, h⟩) (fun p q w _ _ _ h => hExT2 ⟨p, q, w, h⟩)
      (fun h => hExT2m ⟨a, b, c, h⟩) (fun h => hExT2m ⟨a, b, d, h⟩)
      (fun ⟨h1, _⟩ => hExT2 ⟨a, b, c, h1⟩)
      (hAvoid {H.φ a, H.φ b} Finset.card_le_two)
  · exact H.no_cycle_avoid_pair hNo2 hNoK hAvoid hmin
      (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3)
      (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3) (by decide : (2 : Fin 4) ≠ 3)
      (fun h => hExT1 ⟨2, 3, h⟩) (fun h => hExT3 ⟨0, 2, 3, h⟩) (fun h => hExT3 ⟨1, 2, 3, h⟩)
      (fun p q _ _ h => hExT4 ⟨p, q, h⟩) (fun p q w _ _ _ h => hExT2 ⟨p, q, w, h⟩)
      (fun h => hExT2m ⟨0, 1, 2, h⟩) (fun h => hExT2m ⟨0, 1, 3, h⟩)
      (fun ⟨h1, _⟩ => hExT2 ⟨0, 1, 2, h1⟩)
      (hAvoid {H.φ 0, H.φ 1} Finset.card_le_two)

/-- Lovász's theorem (1965): every finite graph with no two vertex-disjoint cycles and no
feedback vertex set of size `≤ 2` contains a Kuratowski subdivision (`K₅` or `K₃,₃`). -/
theorem lovasz_kuratowski :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      NoTwoDisjointCycles G →
      (∀ S : Finset (Fin n), S.card ≤ 2 → HasCycleAvoid G S) →
      HasKuratowski G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hNo2 hAvoid
    have hn5 : 5 ≤ n := card_ge_five hAvoid
    by_cases h5 : n = 5
    · subst h5; exact hasKuratowski_of_card_five hAvoid
    · have hn6 : 6 ≤ n := by omega
      by_cases hdeg1 : ∃ v : Fin n, (G.neighborFinset v).card ≤ 1
      · obtain ⟨v, hv⟩ := hdeg1
        exact deg_le_one_step hNo2 hAvoid v hv (ih (n - 1) (by omega))
      · by_cases hdeg2 : ∃ v : Fin n, (G.neighborFinset v).card = 2
        · obtain ⟨v, hv⟩ := hdeg2
          exact deg_two_step hNo2 hAvoid v hv (ih (n - 1) (by omega))
        · have hmin : ∀ v : Fin n, 3 ≤ (G.neighborFinset v).card := by
            intro v
            have h1 : ¬ (G.neighborFinset v).card ≤ 1 := fun h => hdeg1 ⟨v, h⟩
            have h2 : (G.neighborFinset v).card ≠ 2 := fun h => hdeg2 ⟨v, h⟩
            omega
          by_contra hNoK
          obtain ⟨φ, P, hP, hmid, hdisj⟩ := exists_K4_subdiv hn6 hNo2 hAvoid hmin
          exact K4Data.k4_bridge_contra
            ⟨φ, P, fun e => (hP e).1, fun e => (hP e).2.1, fun e => (hP e).2.2.1, fun e => (hP e).2.2.2, hmid, hdisj⟩
            hNo2 hNoK hAvoid hmin

end JonesH1

theorem OMA.solution : OMA.R_opg_jones_conjecture_R1_H1_R1.H1 := by
  intro V _ G hPlanar _ _ _ _ hcp
  classical
  rw [hcp]
  by_contra hgt
  have hNoFVS : ∀ X : Finset V, X.card ≤ 2 → ¬ (G.induce ((X : Set V)ᶜ)).IsAcyclic := by
    intro X hX hAc
    have hmem : X.card ∈ {k | ∃ Y : Finset V, Y.card = k ∧ (G.induce ((Y : Set V)ᶜ)).IsAcyclic} :=
      ⟨X, rfl, hAc⟩
    have hle : OMA.S_opg_jones_conjecture.feedbackVertexNumber G ≤ X.card := Nat.sInf_le hmem
    omega
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eV.symm
  have hPl' : JonesH1.Planar G' := JonesH1.planar_of_isPlanar G eV hPlanar
  have hNoK : ¬ JonesH1.HasKuratowski G' := JonesH1.not_hasKuratowski_of_planar hPl'
  have hNo2 : JonesH1.NoTwoDisjointCycles G' := by
    intro u₁ u₂ c₁ c₂ hc₁ hc₂
    by_contra hdisj
    push Not at hdisj
    let hom : G' →g G := ⟨eV.symm, fun h => h⟩
    have hc₁' : (c₁.map hom).IsCycle := hc₁.map eV.symm.injective
    have hc₂' : (c₂.map hom).IsCycle := hc₂.map eV.symm.injective
    have hpack2 : OMA.S_opg_jones_conjecture.HasCyclePacking G 2 := by
      refine ⟨fun i => match i with
          | ⟨0, _⟩ => ⟨eV.symm u₁, c₁.map hom⟩
          | ⟨1, _⟩ => ⟨eV.symm u₂, c₂.map hom⟩,
        fun i => by fin_cases i; exact hc₁'; exact hc₂',
        fun i j hij v hv1 hv2 => ?_⟩
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · dsimp only at hv1 hv2
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hv1 hv2
        rcases hv1 with ⟨a₁, ha₁, rfl⟩
        rcases hv2 with ⟨a₂, ha₂, hEq⟩
        exact hdisj a₁ ha₁ (eV.symm.injective hEq ▸ ha₂)
      · dsimp only at hv1 hv2
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hv1 hv2
        rcases hv1 with ⟨a₁, ha₁, rfl⟩
        rcases hv2 with ⟨a₂, ha₂, hEq⟩
        exact hdisj a₂ ha₂ (eV.symm.injective hEq.symm ▸ ha₁)
      · exact hij rfl
    have hle2 : 2 ≤ OMA.S_opg_jones_conjecture.cyclePackingNumber G :=
      le_csSup (OMA.R_opg_jones_conjecture_R1_H1_R1.bddAbove_cyclePacking V G) hpack2
    omega
  have hAvoid : ∀ S : Finset (Fin (Fintype.card V)), S.card ≤ 2 → JonesH1.HasCycleAvoid G' S := by
    intro S hS
    let X : Finset V := S.image eV.symm
    have hX : X.card ≤ 2 := Finset.card_image_le.trans hS
    have hnotAc := hNoFVS X hX
    let S' : Set V := (X : Set V)ᶜ
    have hex : ∃ (u : S') (c : (G.induce S').Walk u u), c.IsCycle := by
      by_contra hno; exact hnotAc fun u c hc => hno ⟨u, c, hc⟩
    obtain ⟨u, c, hc⟩ := hex
    let hom : G.induce S' →g G' :=
      ⟨fun x => eV x.1, fun {a b} hab => by
        show G.Adj (eV.symm (eV a.1)) (eV.symm (eV b.1))
        simpa using hab⟩
    have hinj : Function.Injective hom := eV.injective.comp Subtype.val_injective
    refine ⟨eV u.1, c.map hom, hc.map hinj, fun v hv hvS => ?_⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
    rcases hv with ⟨x, _, rfl⟩
    have hxX : x.1 ∈ X := Finset.mem_image.mpr ⟨eV x.1, hvS, eV.symm_apply_apply x.1⟩
    exact x.2 hxX
  exact hNoK (JonesH1.lovasz_kuratowski (Fintype.card V) G' hNo2 hAvoid)
