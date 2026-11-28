import OMAStatements.S_oeis_a224292

open OMA.S_oeis_a224292


namespace A224292.Insert

def larger (x : Nat) (w : Word) := w.filter (fun y => decide (x < y))

/-- Counts ordered choices of two positions with the chosen comparison. -/
def pairs (d : Direction) : Word → Nat
  | [] => 0
  | c :: rest => rest.countP (d.matches c) + pairs d rest

/-- Counts 123 (up) or 132 (down). -/
def triples (d : Direction) : Word → Nat
  | [] => 0
  | b :: rest => pairs d (larger b rest) + triples d rest

/-- Counts 1234 (up) or 1243 (down). -/
def quads (d : Direction) : Word → Nat
  | [] => 0
  | a :: rest => triples d (larger a rest) + quads d rest

private theorem pairs_positions (d : Direction) (b : Nat) (s : Word) :
    pairs d (larger b s) =
      sumPositions (fun c u => if b < c then
        u.countP (fun e => decide (b < e) && d.matches c e) else 0) s := by
  induction s with
  | nil => rfl
  | cons c u ih =>
    by_cases hc : b < c <;>
      simp [larger, hc, pairs, sumPositions, List.countP_filter, Bool.and_comm] at *
    all_goals exact ih

private theorem larger_nested {a b : Nat} (hab : a < b) (w : Word) :
    larger b (larger a w) = larger b w := by
  induction w with
  | nil => rfl
  | cons x s ih =>
    by_cases hbx : b < x
    · simp [larger, hbx, Nat.lt_trans hab hbx] at *
      exact ih
    · by_cases hax : a < x <;> simp [larger, hbx, hax] at * <;> exact ih

private theorem triples_positions (d : Direction) (a : Nat) (s : Word) :
    triples d (larger a s) =
      sumPositions (fun b t => if a < b then
        sumPositions (fun c u => if b < c then
          u.countP (fun e => decide (b < e) && d.matches c e) else 0) t
        else 0) s := by
  induction s with
  | nil => rfl
  | cons b t ih =>
    by_cases hab : a < b
    · have he : larger a (b :: t) = b :: larger a t := by simp [larger, hab]
      simp only [he, triples, larger_nested hab, pairs_positions, ih, sumPositions, if_pos hab]
    · have he : larger a (b :: t) = larger a t := by simp [larger, hab]
      simp only [he, ih, sumPositions, if_neg hab, Nat.zero_add]

theorem quads_eq_quadPositions (d : Direction) (w : Word) :
    quads d w = quadPositions d w := by
  induction w with
  | nil => rfl
  | cons a s ih => simp only [quads, quadPositions, sumPositions, triples_positions] at *; omega

theorem quads_insert (d : Direction) (pre suf : Word) (m : Nat)
    (hm : ∀ x ∈ pre ++ suf, m < x) :
    quads d (pre ++ m :: suf) = quads d (pre ++ suf) + triples d suf := by
  induction pre with
  | nil =>
    have h : larger m suf = suf := List.filter_eq_self.mpr (by simpa using hm)
    simp [quads, h, Nat.add_comm]
  | cons a pre ih =>
    have ha : m < a := hm a (by simp)
    have tail : ∀ x ∈ pre ++ suf, m < x := fun x hx => hm x (by simp [hx])
    have h : larger a (pre ++ m :: suf) = larger a (pre ++ suf) := by
      simp [larger, List.filter_append, Nat.not_lt.mpr (Nat.le_of_lt ha)]
    simp only [List.cons_append, quads, h, ih tail]
    omega

def Light (w : Word) : Prop := w.length < 2

def TwoDescending (w : Word) : Prop := ∃ x y, w = [x,y] ∧ y < x

/-- At every suffix head, fewer than two later letters exceed that head. -/
def NoHeavy : Word → Prop
  | [] => True
  | b :: rest => Light (larger b rest) ∧ NoHeavy rest

theorem noHeavy_iff_all_splits (w : Word) :
    NoHeavy w ↔ ∀ p b s, w = p ++ b :: s → (larger b s).length < 2 := by
  induction w with
  | nil =>
    constructor
    · intro _ p b s h
      cases p <;> simp at h
    · intro _; trivial
  | cons x t ih =>
    constructor
    · rintro ⟨hx, ht⟩ p b s h
      cases p with
      | nil => cases h; exact hx
      | cons y p =>
        exact ih.mp ht p b s (List.cons.inj h).2
    · intro h
      exact ⟨h [] x t rfl, ih.mpr (fun p b s he => h (x :: p) b s (by simp [he]))⟩

/-- Exactly one suffix head is heavy, and its two larger letters descend. -/
def OneHeavyDescending : Word → Prop
  | [] => False
  | b :: rest =>
    (TwoDescending (larger b rest) ∧ NoHeavy rest) ∨
    (Light (larger b rest) ∧ OneHeavyDescending rest)

private theorem count_comparisons (x : Nat) (w : Word) (h : x ∉ w) :
    w.countP (Direction.up.matches x) + w.countP (Direction.down.matches x) = w.length := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    have hxy : x ≠ y := fun he => h (by simp [he])
    have ht := ih (fun hx => h (List.mem_cons_of_mem _ hx))
    rcases Nat.lt_or_gt_of_ne hxy with hlt | hgt
    · simp [Direction.matches, hlt, Nat.not_lt.mpr (Nat.le_of_lt hlt)] at *
      omega
    · simp [Direction.matches, hgt, Nat.not_lt.mpr (Nat.le_of_lt hgt)] at *
      omega

private theorem pairs_step (x : Nat) (w : Word) (h : x ∉ w) :
    pairs .up (x :: w) + pairs .down (x :: w) =
      w.length + (pairs .up w + pairs .down w) := by
  have := count_comparisons x w h
  simp only [pairs]
  omega

private theorem pairs_zero (w : Word) (h : w.Nodup) :
    (pairs .up w = 0 ∧ pairs .down w = 0) ↔ Light w := by
  cases w with
  | nil => simp [pairs, Light]
  | cons x w =>
    have hs := pairs_step x w (List.nodup_cons.mp h).1
    cases w with
    | nil => simp [pairs, Light]
    | cons y w =>
      simp [Light] at *
      omega

private theorem pairs_one (w : Word) (h : w.Nodup) :
    (pairs .up w = 0 ∧ pairs .down w = 1) ↔ TwoDescending w := by
  cases w with
  | nil => simp [pairs, TwoDescending]
  | cons x w =>
    have hs := pairs_step x w (List.nodup_cons.mp h).1
    cases w with
    | nil => simp [pairs, TwoDescending]
    | cons y w =>
      cases w with
      | nil =>
        by_cases hy : y < x
        · simp [pairs, Direction.matches, TwoDescending, hy, Nat.not_lt.mpr (Nat.le_of_lt hy)]
        · simp [pairs, Direction.matches, TwoDescending, hy]
      | cons z w =>
        simp [TwoDescending] at *
        omega

theorem triples_zero (w : Word) (hw : w.Nodup) :
    (triples .up w = 0 ∧ triples .down w = 0) ↔ NoHeavy w := by
  induction w with
  | nil => simp [triples, NoHeavy]
  | cons b rest ih =>
    have ht := (List.nodup_cons.mp hw).2
    have hp := pairs_zero (larger b rest) (ht.filter _)
    have hr := ih ht
    simp only [triples, NoHeavy, ← hp, ← hr]
    omega

theorem triples_one (w : Word) (hw : w.Nodup) :
    (triples .up w = 0 ∧ triples .down w = 1) ↔ OneHeavyDescending w := by
  induction w with
  | nil => simp [triples, OneHeavyDescending]
  | cons b rest ih =>
    have ht := (List.nodup_cons.mp hw).2
    have hp₀ := pairs_zero (larger b rest) (ht.filter _)
    have hp₁ := pairs_one (larger b rest) (ht.filter _)
    have hr₀ := triples_zero rest ht
    have hr₁ := ih ht
    simp only [triples, OneHeavyDescending, ← hp₀, ← hp₁, ← hr₀, ← hr₁]
    omega

theorem preserves_avoidance (pre suf : Word) (m : Nat)
    (hm : ∀ x ∈ pre ++ suf, m < x) (hs : suf.Nodup)
    (hu : quads .up (pre ++ suf) = 0) (hd : quads .down (pre ++ suf) = 0) :
    (quads .up (pre ++ m :: suf) = 0 ∧ quads .down (pre ++ m :: suf) = 0) ↔
      NoHeavy suf := by
  simpa [quads_insert _ pre suf m hm, hu, hd] using triples_zero suf hs

theorem first_single_1243 (pre suf : Word) (m : Nat)
    (hm : ∀ x ∈ pre ++ suf, m < x) (hs : suf.Nodup)
    (hu : quads .up (pre ++ suf) = 0) (hd : quads .down (pre ++ suf) = 0) :
    (quads .up (pre ++ m :: suf) = 0 ∧ quads .down (pre ++ m :: suf) = 1) ↔
      OneHeavyDescending suf := by
  simpa [quads_insert _ pre suf m hm, hu, hd] using triples_one suf hs

example : quadPositions .down [5, 0, 2, 4, 1, 3] = 1 ∧
    quadPositions .up [5, 0, 2, 4, 1, 3] = 0 := by decide


end A224292.Insert

namespace A224292

theorem closedForm {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (x d v e a : R) (hd : d^2 = 1 - 6*x + x^2)
    (hv : 4*x*v = 1 + x - d) (he : e*(1-2*x*v) = 1)
    (ha : 2*a = x^2*v*e^2*((1-2*x)*e-1)) :
    8*x^2*a = P x - Q x*d := by
  have h : (1-x+d)*e = 2 := by linear_combination 2*he + e*hv
  have h' : 2*x*e = 1-x-d := by
    apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
    linear_combination (1-x-d)*h + e*hd
  have prod : (1+x-d)*(1-x-d)^2*((1-2*x)*(1-x-d)-2*x) = 8*(P x-Q x*d) := by
    unfold P Q
    linear_combination (d^2*(1-2*x)+d*(-4*x^2+12*x-4)-2*x^3+27*x^2-32*x+7)*hd
  rw [← hv, ← h'] at prod
  apply mul_left_cancel₀ (show (8:R) ≠ 0 by norm_num)
  linear_combination 32*x^2*ha + prod

open PowerSeries

private theorem coeff_scale (n j : ℕ) (f : (PowerSeries ℚ)) :
    (coeff (R := ℚ)) n ((j : (PowerSeries ℚ))*f) = (j : ℚ)*(coeff (R := ℚ)) n f := by
  simpa [nsmul_eq_mul] using map_nsmul ((coeff (R := ℚ)) n) j f

private noncomputable def shift (j : ℕ) (f : (PowerSeries ℚ)) : (PowerSeries ℚ) := (X : PowerSeries ℚ)^j*f

private theorem coeff_shift (n j : ℕ) (f : (PowerSeries ℚ)) :
    (coeff (R := ℚ)) n (shift j f) = if j ≤ n then (coeff (R := ℚ)) (n-j) f else 0 := coeff_X_pow_mul' ..

private theorem sqrtODE (d : (PowerSeries ℚ)) (hd : d^2 = 1-6*(X : PowerSeries ℚ)+(X : PowerSeries ℚ)^2) :
    derivative ℚ d - 6*shift 1 (derivative ℚ d) + shift 2 (derivative ℚ d)
      = shift 1 d - 3*d := by
  have der := congrArg (derivative ℚ) hd
  have dc : derivative ℚ (6:(PowerSeries ℚ)) = 0 := by
    simpa only [map_ofNat] using (derivative_C (r := (6:ℚ)))
  simp [Derivation.leibniz, smul_eq_mul, dc] at der
  unfold shift
  apply mul_left_cancel₀ (show (2:(PowerSeries ℚ)) ≠ 0 by
    intro h
    have hh : C (2 : ℚ) = C (0 : ℚ) := by simpa only [map_ofNat, map_zero] using h
    have := C_injective hh
    norm_num at this)
  linear_combination d*der - 2*(derivative ℚ d)*hd

theorem sqrtStep (d : (PowerSeries ℚ)) (hd : d^2 = 1-6*(X : PowerSeries ℚ)+(X : PowerSeries ℚ)^2) (k : ℕ) :
    ((k:ℚ)+3)*(coeff (R := ℚ)) (k+3) d - (6*((k:ℚ)+3)-9)*(coeff (R := ℚ)) (k+2) d
      + ((k:ℚ)+3-3)*(coeff (R := ℚ)) (k+1) d = 0 := by
  have h := congrArg ((coeff (R := ℚ)) (k+2)) (sqrtODE d hd)
  simp [coeff_shift, coeff_derivative, show ∀ f:(PowerSeries ℚ), (coeff (R := ℚ)) (k+2) (6*f)=6*(coeff (R := ℚ)) (k+2) f from
    coeff_scale (k+2) 6, show ∀ f:(PowerSeries ℚ), (coeff (R := ℚ)) (k+2) (3*f)=3*(coeff (R := ℚ)) (k+2) f from
    coeff_scale (k+2) 3] at h
  linear_combination h

private theorem shiftedForm (a d : (PowerSeries ℚ)) (ha : 8*(X : PowerSeries ℚ)^2*a = P (X : PowerSeries ℚ) - Q (X : PowerSeries ℚ)*d) :
    8*shift 2 a = 1 - 10*shift 1 1 + 29*shift 2 1 - 24*shift 3 1 + 4*shift 4 1
      - d + 7*shift 1 d - 12*shift 2 d + 4*shift 3 d := by
  unfold P Q at ha
  unfold shift
  linear_combination ha

private theorem coeff_form (a d : (PowerSeries ℚ)) (ha : 8*(X : PowerSeries ℚ)^2*a = P (X : PowerSeries ℚ) - Q (X : PowerSeries ℚ)*d) (k : ℕ) :
    8*(coeff (R := ℚ)) (k+3) a = -(coeff (R := ℚ)) (k+5) d + 7*(coeff (R := ℚ)) (k+4) d - 12*(coeff (R := ℚ)) (k+3) d + 4*(coeff (R := ℚ)) (k+2) d := by
  have h := congrArg ((coeff (R := ℚ)) (k+5)) (shiftedForm a d ha)
  have ss (j : ℕ) (f : (PowerSeries ℚ)) := coeff_scale (k+5) j f
  simp [show ∀ f:(PowerSeries ℚ), (coeff (R := ℚ)) (k+5) (8*f)=8*(coeff (R := ℚ)) (k+5) f from ss 8,
    show ∀ f:(PowerSeries ℚ), (coeff (R := ℚ)) (k+5) (10*f)=10*(coeff (R := ℚ)) (k+5) f from ss 10,
    show ∀ f:(PowerSeries ℚ), (coeff (R := ℚ)) (k+5) (29*f)=29*(coeff (R := ℚ)) (k+5) f from ss 29,
    show ∀ f:(PowerSeries ℚ), (coeff (R := ℚ)) (k+5) (24*f)=24*(coeff (R := ℚ)) (k+5) f from ss 24,
    show ∀ f:(PowerSeries ℚ), (coeff (R := ℚ)) (k+5) (4*f)=4*(coeff (R := ℚ)) (k+5) f from ss 4,
    show ∀ f:(PowerSeries ℚ), (coeff (R := ℚ)) (k+5) (7*f)=7*(coeff (R := ℚ)) (k+5) f from ss 7,
    show ∀ f:(PowerSeries ℚ), (coeff (R := ℚ)) (k+5) (12*f)=12*(coeff (R := ℚ)) (k+5) f from ss 12,
    coeff_shift, coeff_one] at h
  exact h

private theorem recTail (a d : (PowerSeries ℚ)) (hd : d^2 = 1-6*(X : PowerSeries ℚ)+(X : PowerSeries ℚ)^2)
    (ha : 8*(X : PowerSeries ℚ)^2*a = P (X : PowerSeries ℚ) - Q (X : PowerSeries ℚ)*d) (k : ℕ) :
    L₁ (k+6) ((coeff (R := ℚ)) (k+6) a) ((coeff (R := ℚ)) (k+5) a) ((coeff (R := ℚ)) (k+4) a) ((coeff (R := ℚ)) (k+3) a) = 0 ∧
    L₂ (k+6) ((coeff (R := ℚ)) (k+6) a) ((coeff (R := ℚ)) (k+5) a) ((coeff (R := ℚ)) (k+4) a) = 0 := by
  have a0 := coeff_form a d ha k
  have a1 := coeff_form a d ha (k+1)
  have a2 := coeff_form a d ha (k+2)
  have a3 := coeff_form a d ha (k+3)
  have s1 := sqrtStep d hd (k+1)
  have s2 := sqrtStep d hd (k+2)
  have s3 := sqrtStep d hd (k+3)
  have s4 := sqrtStep d hd (k+4)
  have s5 := sqrtStep d hd (k+5)
  push_cast at s1 s2 s3 s4 s5
  let n : ℚ := k+6
  constructor
  · change L₁ n _ _ _ _ = 0
    unfold L₁
    linear_combination
      (3*(n+2)*(n-4)*a3 - (17*n^2-58*n+75)*a2 - 3*(n^2-8*n+18)*a1 + (n-3)*(n-5)*a0
      - 3*(n-4)*s5 - (57-20*n)*s4 - (29*n-37)*s3 + 36*s2 + 4*(n-3)*s1)/8
  · change L₂ n _ _ _ = 0
    unfold L₂
    linear_combination
      ((n-4)*(n+2)*(14*n-37)*a3 - 6*(14*n^3-86*n^2+185*n-140)*a2
      + (n-4)*(n-2)*(14*n-23)*a1 - (n-4)*(14*n-37)*s5
      + (98*n^2-553*n+788)*s4 - 12*(14*n^2-65*n+78)*s3 + 4*(n-2)*(14*n-23)*s2)/8

private theorem coeff_ofNat_mul (n j : ℕ) [j.AtLeastTwo] (f : (PowerSeries ℚ)) :
    (coeff (R := ℚ)) n (OfNat.ofNat j * f) = (OfNat.ofNat j : ℚ) * (coeff (R := ℚ)) n f :=
  coeff_scale n j f

private theorem initial (a d : (PowerSeries ℚ)) (hd : d^2 = 1-6*(X : PowerSeries ℚ)+(X : PowerSeries ℚ)^2) (h0 : (coeff (R := ℚ)) 0 d = 1)
    (ha : 8*(X : PowerSeries ℚ)^2*a = P (X : PowerSeries ℚ) - Q (X : PowerSeries ℚ)*d) :
    (coeff (R := ℚ)) 0 a = 0 ∧ (coeff (R := ℚ)) 1 a = 0 ∧ (coeff (R := ℚ)) 2 a = 0 ∧ (coeff (R := ℚ)) 3 a = 0 ∧ (coeff (R := ℚ)) 4 a = 1 ∧ (coeff (R := ℚ)) 5 a = 10 := by
  have D0 := congrArg ((coeff (R := ℚ)) 0) (sqrtODE d hd)
  have D1 := congrArg ((coeff (R := ℚ)) 1) (sqrtODE d hd)
  have D2 := sqrtStep d hd 0
  have D3 := sqrtStep d hd 1
  have D4 := sqrtStep d hd 2
  have D5 := sqrtStep d hd 3
  have D6 := sqrtStep d hd 4
  have A0 := congrArg ((coeff (R := ℚ)) 2) (shiftedForm a d ha)
  have A1 := congrArg ((coeff (R := ℚ)) 3) (shiftedForm a d ha)
  have A2 := congrArg ((coeff (R := ℚ)) 4) (shiftedForm a d ha)
  have A3 := coeff_form a d ha 0
  have A4 := coeff_form a d ha 1
  have A5 := coeff_form a d ha 2
  simp only [map_sub, map_add, coeff_ofNat_mul (j:=3), coeff_ofNat_mul (j:=6),
    coeff_ofNat_mul (j:=8), coeff_ofNat_mul (j:=10), coeff_ofNat_mul (j:=29),
    coeff_ofNat_mul (j:=24), coeff_ofNat_mul (j:=4), coeff_ofNat_mul (j:=7),
    coeff_ofNat_mul (j:=12), coeff_shift, coeff_derivative, coeff_one] at D0 D1 A0 A1 A2
  norm_num [-coeff_zero_eq_constantCoeff] at D0 D1 D2 D3 D4 D5 D6 A0 A1 A2 A3 A4 A5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem recurrences (a d : (PowerSeries ℚ)) (hd : d^2 = 1-6*(X : PowerSeries ℚ)+(X : PowerSeries ℚ)^2) (h0 : (coeff (R := ℚ)) 0 d = 1)
    (ha : 8*(X : PowerSeries ℚ)^2*a = P (X : PowerSeries ℚ) - Q (X : PowerSeries ℚ)*d) (n : ℕ) (hn : 3 ≤ n) :
    L₁ n ((coeff (R := ℚ)) n a) ((coeff (R := ℚ)) (n-1) a) ((coeff (R := ℚ)) (n-2) a) ((coeff (R := ℚ)) (n-3) a) = 0 ∧
    L₂ n ((coeff (R := ℚ)) n a) ((coeff (R := ℚ)) (n-1) a) ((coeff (R := ℚ)) (n-2) a) = 0 := by
  by_cases ht : 6 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k+6 := ⟨n-6, by omega⟩
    simpa using recTail a d hd ha k
  · obtain ⟨hA0,hA1,hA2,hA3,hA4,hA5⟩ := initial a d hd h0 ha
    interval_cases n <;> norm_num [L₁, L₂, hA0, hA1, hA2, hA3, hA4, hA5]

theorem fromCountingSeries (a d v e : (PowerSeries ℚ)) (hd : d^2 = 1-6*(X : PowerSeries ℚ)+(X : PowerSeries ℚ)^2)
    (h0 : (coeff (R := ℚ)) 0 d = 1) (hv : 4*(X : PowerSeries ℚ)*v = 1+(X : PowerSeries ℚ)-d) (he : e*(1-2*(X : PowerSeries ℚ)*v) = 1)
    (ha : 2*a = (X : PowerSeries ℚ)^2*v*e^2*((1-2*(X : PowerSeries ℚ))*e-1)) :
    8*(X : PowerSeries ℚ)^2*a = P (X : PowerSeries ℚ) - Q (X : PowerSeries ℚ)*d ∧ ∀ n : ℕ, 3 ≤ n →
    L₁ n ((coeff (R := ℚ)) n a) ((coeff (R := ℚ)) (n-1) a) ((coeff (R := ℚ)) (n-2) a) ((coeff (R := ℚ)) (n-3) a) = 0 ∧
    L₂ n ((coeff (R := ℚ)) n a) ((coeff (R := ℚ)) (n-1) a) ((coeff (R := ℚ)) (n-2) a) = 0 := by
  let _ : CharZero (PowerSeries ℚ) := (constantCoeff (R := ℚ)).charZero
  have h := closedForm (X : PowerSeries ℚ) d v e a hd hv he ha
  exact ⟨h, recurrences a d hd h0 h⟩

theorem transferConstant :
    let s := Real.sqrt 2
    let r := 3-2*s
    0 < r ∧ r*(1+s)^2 = 1 ∧
    Q r * Real.sqrt (1-r^2) / (16*r^2) = (3-s) / ((2:ℝ)^(5/4:ℝ)*(1+s)) := by
  let s := Real.sqrt 2
  let t := Real.sqrt s
  let r := 3-2*s
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg s
  have ht : t^2 = s := Real.sq_sqrt hs0
  have hr : 0 < r := by dsimp [r]; nlinarith
  have hq : Q r = r^2*(6*s-4) := by unfold Q r; linear_combination 8*(s-1)*hs
  have hb : 1-r^2 = (s*t*(2-s))^2 := by
    unfold r
    linear_combination -(s^2*(s-2)^2)*ht - ((s-2)*(s^2-2*s+2))*hs
  have hnon : 0 ≤ s*t*(2-s) := mul_nonneg (mul_nonneg hs0 ht0) (by nlinarith)
  have hroot : Real.sqrt (1-r^2) = s*t*(2-s) := by rw [hb, Real.sqrt_sq hnon]
  have ht' : t = (2:ℝ)^(1/4:ℝ) := by
    dsimp [t,s]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpow : (2:ℝ)^(5/4:ℝ) = 2*t := by
    rw [show (5/4:ℝ) = 1+1/4 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one, ht']
  have hp : 0 < t := by nlinarith
  refine ⟨hr, ?_, ?_⟩
  · change r*(1+s)^2 = 1
    unfold r
    linear_combination (-2*s-1)*hs
  · change Q r * Real.sqrt (1-r^2) / (16*r^2) = (3-s) / ((2:ℝ)^(5/4:ℝ)*(1+s))
    rw [hq, hroot, hpow]
    field_simp
    linear_combination (-4*s*(s-2)*(s+1)*(3*s-2))*ht - 4*(3*s^3-5*s^2+2*s-6)*hs

end A224292


namespace A224292.Counts
open A224292.Insert

abbrev Mark := Nat × Nat

def mark (b : Nat) (s : Word) : Mark := (pairs .up (larger b s), pairs .down (larger b s))

def prefixMarks : Word → Word → List Mark
  | [], _ => []
  | b :: p, s => prefixMarks p s ++ [mark b (p ++ s)]

def marks (w : Word) := prefixMarks w []

theorem prefix_split (p s u : Word) :
    prefixMarks (p ++ s) u = prefixMarks s u ++ prefixMarks p (s ++ u) := by
  induction p with
  | nil => simp [prefixMarks]
  | cons b p ih => simp [prefixMarks, ih, List.append_assoc]

theorem marks_split (p s : Word) : marks (p ++ s) = marks s ++ prefixMarks p s := by
  simp [marks, prefix_split]

@[simp] theorem prefix_len (p s : Word) : (prefixMarks p s).length = p.length := by
  induction p <;> simp_all [prefixMarks]

@[simp] theorem marks_len (w : Word) : (marks w).length = w.length := prefix_len ..

def total (ms : List Mark) : Mark := ((ms.map Prod.fst).sum, (ms.map Prod.snd).sum)

@[simp] theorem total_nil : total [] = (0,0) := rfl
@[simp] theorem total_cons (c : Mark) (cs : List Mark) :
    total (c :: cs) = (c.1 + (total cs).1, c.2 + (total cs).2) := by simp [total]

theorem total_marks (w : Word) : total (marks w) = (triples .up w, triples .down w) := by
  induction w with
  | nil => rfl
  | cons b s ih =>
    have h : marks (b :: s) = marks s ++ [mark b s] := by simp [marks, prefixMarks]
    simpa [h, total, mark, triples, Nat.add_comm] using ih

def h : List Mark → Nat
  | [] => 1
  | (0,0) :: cs => h cs + 1
  | _ :: _ => 1

def k : List Mark → Nat
  | [] => 0
  | (0,0) :: cs => k cs
  | (0,1) :: cs => h cs
  | _ :: _ => 0

theorem bounds (ms : List Mark) : 1 ≤ h ms ∧ h ms + k ms ≤ ms.length + 1 := by
  induction ms with
  | nil => decide
  | cons c ms ih =>
    rcases c with ⟨a,b⟩; cases a <;> cases b <;> simp_all [h,k] <;>
      first | omega | (rename_i b; cases b <;> simp_all [k]; omega)

theorem prefixes (a b : List Mark) :
    (total a = (0,0) ↔ a.length < h (a++b)) ∧
    (total a = (0,1) ↔ h (a++b) ≤ a.length ∧ a.length < h (a++b) + k (a++b)) := by
  induction a with
  | nil => have := bounds b; simp; omega
  | cons c a ih =>
    obtain ⟨u,v⟩ := c
    rcases hv : total a with ⟨i,j⟩
    simp [hv] at ih
    cases u <;> cases v <;> simp [hv,h,k] <;>
      first | omega | (rename_i v; cases v <;> simp [k] <;> omega)

private theorem prefix_unchanged (p s : Word) (m : Nat) (hm : ∀ x ∈ p, m < x) :
    prefixMarks p (m :: s) = prefixMarks p s := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    have hmb := hm b (by simp)
    have hl : larger b (p ++ m :: s) = larger b (p ++ s) := by
      simp [larger, List.filter_append, Nat.not_lt.mpr hmb.le]
    simp [prefixMarks, mark, hl, ih (fun x hx => hm x (by simp [hx]))]

theorem marks_insert (p s : Word) (m : Nat) (hm : ∀ x ∈ p ++ s, m < x) :
    marks (p ++ m :: s) = marks s ++ (pairs .up s, pairs .down s) :: prefixMarks p s := by
  have hl : larger m s = s := List.filter_eq_self.mpr (by simpa using fun x hx => hm x (List.mem_append_right _ hx))
  have hms : marks (m :: s) = marks s ++ [mark m s] := by simp [marks, prefixMarks]
  simp [marks_split, hms, prefix_unchanged p s m (fun x hx => hm x (by simp [hx])), mark, hl,
    List.append_assoc]

def H (w : Word) := h (marks w)
def K (w : Word) := k (marks w)

theorem gap_classes (p s : Word) :
    ((triples .up s = 0 ∧ triples .down s = 0) ↔ s.length < H (p ++ s)) ∧
    ((triples .up s = 0 ∧ triples .down s = 1) ↔
      H (p ++ s) ≤ s.length ∧ s.length < H (p ++ s) + K (p ++ s)) := by
  simpa [H, K, marks_split, total_marks] using prefixes (marks s) (prefixMarks p s)

private theorem profile_zero (a b : List Mark) (ha : total a = (0,0)) :
    h (a++b) = a.length + h b ∧ k (a++b) = k b := by
  induction a with
  | nil => simp
  | cons c a ih =>
    obtain ⟨u,v⟩ := c
    rcases ht : total a with ⟨i,j⟩
    simp [ht] at ha
    rcases ha with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
    have := ih ht
    simp [h,k]; omega

private theorem h_after_heavy (a b c : List Mark) (ha : total a ≠ (0,0)) :
    h (a++b) = h (a++c) := by
  induction a with
  | nil => simp at ha
  | cons m a ih =>
    obtain ⟨u,v⟩ := m; cases u <;> cases v <;> simp_all [h]

theorem marked_child_H (p s : Word) (m : Nat) (hm : ∀ x ∈ p ++ s, m < x)
    (ht : H (p ++ s) ≤ s.length) : H (p ++ m :: s) = H (p ++ s) := by
  have hz := (gap_classes p s).1
  rw [H, marks_insert p s m hm, H, marks_split]
  apply h_after_heavy
  simpa [total_marks] using (show ¬(triples .up s = 0 ∧ triples .down s = 0) by omega)

private theorem safe_profile (p s : Word) (m : Nat) (hm : ∀ x ∈ p ++ s, m < x)
    (ht : s.length < H (p ++ s)) :
    let b := prefixMarks p s
    let c := (pairs .up s,pairs .down s)
    H (p ++ s) = s.length + h b ∧ K (p ++ s) = k b ∧
    H (p ++ m :: s) = s.length + h (c :: b) ∧ K (p ++ m :: s) = k (c :: b) := by
  have hz := (gap_classes p s).1.mpr ht
  have z : total (marks s) = (0,0) := by simp [total_marks,hz]
  have t := profile_zero (marks s) (prefixMarks p s) z
  have t' := profile_zero (marks s) ((pairs .up s,pairs .down s)::prefixMarks p s) z
  simpa [H,K,marks_split,marks_insert p s m hm] using And.intro t.1 (And.intro t.2 t')

theorem active_child (p s : Word) (m : Nat) (hm : ∀ x ∈ p ++ s, m < x) (hs : s.Nodup)
    (ht : s.length < H (p ++ s)) :
    H (p ++ m :: s) = (if s.length < 2 then H (p ++ s) + 1 else s.length + 1) ∧
    K (p ++ m :: s) = (if s.length < 2 then K (p ++ s) else
      if s.length = 2 ∧ pairs .down s = 1 then H (p ++ s) - s.length else 0) := by
  have hz := (gap_classes p s).1.mpr ht
  have hzero := (triples_zero s hs).mp hz
  have hno : ¬ OneHeavyDescending s := by
    intro ho; have := (triples_one s hs).mpr ho; omega
  have hl : larger m s = s := List.filter_eq_self.mpr (by simpa using fun x hx => hm x (List.mem_append_right _ hx))
  have hnd : (m::s).Nodup := List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (hm m (by simp [h])), hs⟩
  have z := triples_zero (m::s) hnd
  have o := triples_one (m::s) hnd
  simp [triples, hl, hz, NoHeavy, Light, hzero] at z
  simp [triples, hl, hz, OneHeavyDescending, hno, hzero] at o
  have olen : TwoDescending s → s.length = 2 := by rintro ⟨x,y,rfl,_⟩; rfl
  have uv : s.length = 2 → pairs .down s = 1 → pairs .up s = 0 := by
    intro hl hd
    obtain ⟨x,y,rfl⟩ : ∃ x y, s = [x,y] := by
      cases s with
      | nil => simp at hl
      | cons x s => cases s with
        | nil => simp at hl
        | cons y s => cases s <;> simp_all
    by_cases hy : y < x
    · exact (o.mpr ⟨x,y,rfl,hy⟩).1
    · simp [pairs, Direction.matches, hy] at hd
  obtain ⟨hp,kp,hc,kc⟩ := safe_profile p s m hm ht
  rw [hc,kc,hp,kp]
  generalize he1 : pairs .up s = u at *
  generalize he2 : pairs .down s = v at *
  cases u <;> cases v <;> simp_all [h,k] <;>
    first | omega | (rename_i v; cases v <;> simp_all [k])

def desc (w : Word) : Bool := match w.reverse with
  | y :: x :: _ => decide (y < x)
  | _ => false

theorem desc_insert (p s : Word) (m : Nat) (hm : ∀ x ∈ p ++ s, m < x)
    (hne : p ++ s ≠ []) : desc (p ++ m :: s) =
    (if s.length = 0 then true else if s.length = 1 then false else desc (p ++ s)) := by
  simp only [desc, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  have len := List.length_reverse (as := s)
  have memrev (y : Nat) (hy : y ∈ s.reverse) : m < y := hm _ (by simp_all)
  cases he : s.reverse with
  | nil =>
    simp [he] at len
    have se : s = [] := by simpa using he
    have hp : p ≠ [] := by simpa [se] using hne
    cases he' : p.reverse with
    | nil => simp_all
    | cons x ps =>
      have hx : x ∈ p.reverse := by simp [he']
      have hmx := hm x (by simp_all)
      simp [len,hmx]
  | cons y ys =>
    have hy := memrev y (by simp [he])
    cases ys <;> simp [he] at len <;> simp [← len, Nat.not_lt.mpr hy.le]

theorem desc_two (p s : Word) (hs : s.length = 2) : (pairs .down s = 1) ↔ desc (p ++ s) := by
  cases s with
  | nil => simp at hs
  | cons x s => cases s with
    | nil => simp at hs
    | cons y s => cases s <;> simp_all [desc,pairs,Direction.matches]

def childH (v t : Nat) := if t < 2 then v+1 else t+1
def childK (v u : Nat) (d : Bool) (t : Nat) :=
  if t < 2 then u else if t = 2 ∧ d then v-t else 0

def childD (d : Bool) (t : Nat) := if t = 0 then true else if t = 1 then false else d

theorem active_transition (p s : Word) (m : Nat) (hm : ∀ x ∈ p ++ s, m < x)
    (hs : s.Nodup) (hne : p ++ s ≠ []) (ht : s.length < H (p ++ s)) :
    H (p ++ m :: s) = childH (H (p ++ s)) s.length ∧
    K (p ++ m :: s) = childK (H (p ++ s)) (K (p ++ s)) (desc (p ++ s)) s.length ∧
    desc (p ++ m :: s) = childD (desc (p ++ s)) s.length := by
  obtain ⟨hh,hk⟩ := active_child p s m hm hs ht
  refine ⟨hh, ?_, desc_insert p s m hm hne⟩
  by_cases he : s.length = 2
  · simpa [childK, desc_two p s he] using hk
  · simpa [childK, he] using hk

open Finset

def E : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, v => ∑ t ∈ range v, E n (childH v t)

def F : Nat → Nat → Nat → Bool → Nat
  | 0, _, _, _ => 0
  | n+1, v, u, d => (∑ t ∈ range v,
      F n (childH v t) (childK v u d t) (childD d t)) + u * E n v

def pay (n v u : Nat) (d : Bool) (a b : Nat) :=
  if a = 0 ∧ b = 0 then F n v u d else if a = 0 ∧ b = 1 then E n v else 0

def value (n : Nat) (w : Word) := pay n (H w) (K w) (desc w) (quads .up w) (quads .down w)

private def stepValue (n v u : Nat) (d : Bool) (a b t : Nat) :=
  if t < v then pay n (childH v t) (childK v u d t) (childD d t) a b
  else if t < v+u ∧ a = 0 ∧ b = 0 then E n v else 0

private theorem value_child (p s : Word) (m n : Nat) (hm : ∀ x ∈ p ++ s, m < x) (hs : s.Nodup)
    (hne : p ++ s ≠ []) :
    value n (p ++ m :: s) = stepValue n (H (p++s)) (K (p++s)) (desc (p++s))
      (quads .up (p++s)) (quads .down (p++s)) s.length := by
  have ⟨hz,ho⟩ := gap_classes p s
  unfold value stepValue
  rw [quads_insert .up p s m hm, quads_insert .down p s m hm]
  by_cases ht : s.length < H (p++s)
  · obtain ⟨hh,hk,hd⟩ := active_transition p s m hm hs hne ht
    obtain ⟨zu,zd⟩ := hz.mpr ht
    simp [ht,hh,hk,hd,zu,zd]
  · rw [if_neg ht, marked_child_H p s m hm (by omega)]
    unfold pay
    split_ifs <;> first | rfl | omega

private theorem sum_steps (n v u N : Nat) (d : Bool) (a b : Nat) (hN : v+u ≤ N) :
    (∑ t ∈ range N, stepValue n v u d a b t) = pay (n+1) v u d a b := by
  let g := stepValue n v u d a b
  change (∑ t ∈ range N, g t) = _
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [sum_range_add, sum_range_add]
  have mid : (∑ t ∈ range u, g (v+t)) = u * (if a = 0 ∧ b = 0 then E n v else 0) := by
    apply Eq.trans (sum_congr rfl (g := fun _ => if a = 0 ∧ b = 0 then E n v else 0) ?_)
    · simp
    · intro t ht; simp only [mem_range] at ht; simp [g,stepValue,ht]
  have final : (∑ t ∈ range q, g (v+u+t)) = 0 := by
    apply sum_eq_zero; intro t _; simp [g,stepValue, show ¬ v+u+t<v by omega]
  rw [mid,final, Nat.add_zero]
  have firstSum : (∑ t ∈ range v, g t) = ∑ t ∈ range v,
      pay n (childH v t) (childK v u d t) (childD d t) a b := by
    apply sum_congr rfl; intro t ht; simp [g,stepValue,mem_range.mp ht]
  rw [firstSum]
  by_cases hz : a = 0 ∧ b = 0
  · simp [pay, hz, F]
  · by_cases ho : a = 0 ∧ b = 1 <;> simp [pay,hz,ho,E]

private theorem insert_split (w : Word) (i m : Nat) (hi : i ≤ w.length) :
    w.insertIdx i m = w.take i ++ m :: w.drop i := by
  induction w generalizing i with
  | nil =>
    have : i = 0 := by simpa using hi
    simp [this]
  | cons x w ih => cases i <;> simp_all

private theorem children_sum (f : Word → Nat) (m : Nat) (w : Word) :
    ((List.permutations'Aux m w).map f).sum =
      ∑ t ∈ range (w.length+1), f (w.insertIdx (w.length-t) m) := by
  let l := List.permutations'Aux m w
  change (l.map f).sum = _
  rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
  change (∑ i : Fin l.length, f l[i.val]) = _
  simp only [l, List.getElem_permutations'Aux]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (w.insertIdx i m)), List.length_permutations'Aux]
  symm; simpa using sum_range_reflect (fun i => f (w.insertIdx i m)) (w.length+1)

private theorem children_count (m n : Nat) (w : Word) (hm : ∀ x ∈ w, m < x)
    (hnd : w.Nodup) (hne : w ≠ []) :
    ((List.permutations'Aux m w).map (value n)).sum = value (n+1) w := by
  rw [children_sum]
  have hb := (bounds (marks w)).2
  unfold value at ⊢
  rw [← sum_steps n (H w) (K w) (w.length+1) (desc w) (quads .up w) (quads .down w)
    (by simpa [H,K] using hb)]
  apply sum_congr rfl
  intro t ht
  have ht' := mem_range.mp ht
  let i := w.length-t
  have hi : i ≤ w.length := Nat.sub_le ..
  have hsplit := List.take_append_drop i w
  have hlen : (w.drop i).length = t := by simp [i]; omega
  rw [insert_split _ _ _ hi]
  simpa only [value, hsplit, hlen] using value_child (w.take i) (w.drop i) m n
    (by simpa only [hsplit] using hm) ((List.drop_suffix i w).sublist.nodup hnd) (by simpa only [hsplit] using hne)

def grow : Word → (Word → Nat) → Word → Nat
  | [], f, w => f w
  | m :: ms, f, w => grow ms (fun p => ((List.permutations'Aux m p).map f).sum) w

private theorem grow_append (xs ys : Word) (w : Word) (f : Word → Nat) :
    grow (xs++ys) f w = grow ys (grow xs f) w := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem grow_from_empty (xs : Word) (f : Word → Nat) :
    grow xs f [] = (xs.permutations'.map f).sum := by
  induction xs generalizing f with
  | nil => simp [grow]
  | cons x xs ih =>
    simp only [grow, ih, List.permutations', List.map_flatten, List.flatMap_def,
      List.sum_flatten, List.map_map, Function.comp_def]

private def target (w : Word) := if quads .up w = 0 ∧ quads .down w = 1 then 1 else 0

theorem exact_descendants (n : Nat) (w : Word) (hnd : w.Nodup) (hne : w ≠ [])
    (hm : ∀ x ∈ w, n ≤ x) : grow (List.range n) target w = value n w := by
  induction n generalizing w with
  | zero =>
    simp only [List.range_zero,grow,target,value,pay,E,F]
    split_ifs <;> omega
  | succ n ih =>
    rw [List.range_succ,grow_append]
    change ((List.permutations'Aux n w).map (grow (List.range n) target)).sum = _
    rw [←children_count n n w (fun x hx => hm x hx) hnd hne]
    congr 1
    apply List.map_congr_left
    intro y hy
    obtain ⟨⟨i,hi⟩,hiy⟩ := List.get_of_mem hy
    rw [List.get_permutations'Aux] at hiy
    rw [List.length_permutations'Aux] at hi
    have hp := List.perm_insertIdx n w (i:=i) (by omega)
    rw [hiy] at hp
    apply ih
    · exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hn => by have := hm n hn; omega,hnd⟩)
    · intro he; have := hp.length_eq; simp [he] at this
    · intro x hx; have := hp.mem_iff.mp hx
      rcases List.mem_cons.mp this with rfl|hx; exact le_rfl; have := hm x hx; omega

theorem permutations_spec (n : Nat) : (permutations n).Nodup ∧
    ∀ w, w ∈ permutations n ↔ w.Perm (List.range n) :=
  ⟨(List.permutations_perm_permutations' _).nodup_iff.mp (List.nodup_permutations _ List.nodup_range),
    fun _ => List.mem_permutations'⟩

theorem actual_succ (n : Nat) : actual (n+1) = F n 2 0 false := by
  simp only [actual, permutations, ←quads_eq_quadPositions]
  change (((List.range (n+1)).permutations').map target).sum = _
  rw [←grow_from_empty, List.range_succ, grow_append]
  change grow (List.range n) target [n] + 0 = _
  rw [Nat.add_zero, exact_descendants n [n] (by simp) (by simp) (by simp)]
  rfl

theorem actual_zero : actual 0 = 0 := rfl


end A224292.Counts

namespace A224292.Counts
open Finset PowerSeries

private def T {R : Type*} [Semiring R] (f : Nat → R) (j : Nat) : R :=
  2 * f (j+1) + ∑ i ∈ range j, f (i+1)

private theorem e_step (n j : Nat) : E (n+1) (j+2) = T (fun j => E n (j+2)) j := by
  simp only [E, sum_range_succ' (n:=j+1), sum_range_succ' (n:=j), T]
  simp [childH, Nat.add_assoc]; omega

private def U : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, j => 2 * U n (j+1) + E n (j+2)

private theorem f_step (n j k : Nat) (d : Bool) :
    F (n+1) (j+2) k d = F n (j+3) k true + F n (j+3) k false +
      (∑ i ∈ range j, F n (i+3) (if i = 0 ∧ d then j else 0) d) + k * E n (j+2) := by
  simp only [F,sum_range_succ' (n:=j+1),sum_range_succ' (n:=j)]
  have sub (i : Nat) : (if i=0 ∧ d then j-i else 0) = (if i=0 ∧ d then j else 0) := by
    split_ifs with hi; simp [hi.1]; rfl
  simp [childH,childD,childK,Nat.add_assoc,sub]; omega

private theorem affine (n j k : Nat) (d : Bool) :
    F n (j+2) k d = F n (j+2) 0 d + k * U n j := by
  induction n generalizing j k d with
  | zero => simp [F,U]
  | succ n ih =>
    rw [f_step, f_step, ih (j+1) k true, ih (j+1) k false]
    simp [U]; ring

private def S (n j : Nat) := F n (j+2) 0 false + F n (j+2) 0 true

private theorem s_step (n j : Nat) : S (n+1) j = T (S n) j + j * U n 1 := by
  simp only [S, T, f_step, Bool.false_eq_true, and_false, if_false, and_true,
    zero_mul, Nat.add_zero]
  have special (i : Nat) : F n (i+3) (if i=0 then j else 0) true =
      F n (i+3) 0 true + (if i=0 then j * U n 1 else 0) := by
    split_ifs with hi
    · subst i; exact affine n 1 j true
    · simp
  simp_rw [special, ← Nat.add_assoc]
  rw [sum_add_distrib]
  cases j <;> simp [Finset.sum_add_distrib, Nat.add_assoc, two_mul] <;> omega

private theorem root_symmetric (n : Nat) : S n 0 = 2 * F n 2 0 false := by
  cases n with
  | zero => rfl
  | succ n => simp [S, f_step, two_mul]

private noncomputable def ee : (PowerSeries ℚ) := PowerSeries.map (Nat.castRingHom ℚ) largeSchroderSeries
private noncomputable def half : (PowerSeries ℚ) := C (1/2 : ℚ)
private noncomputable def v : (PowerSeries ℚ) := half * (1+ee)

private theorem two_half : 2 * half = 1 := by
  simp [half, ←map_ofNat C, ←map_mul]

private theorem two_v : 2*v = 1+ee := by unfold v; rw [←mul_assoc,two_half,one_mul]

private theorem schroder_eq : ee = 1+(X : PowerSeries ℚ)*ee+(X : PowerSeries ℚ)*ee^2 := by
  simpa [ee] using congrArg (PowerSeries.map (Nat.castRingHom ℚ))
    largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq

private theorem e_inv : ee*(1-2*(X : PowerSeries ℚ)*v)=1 := by
  linear_combination schroder_eq - (X : PowerSeries ℚ)*ee*two_v

private theorem v_quad : 2*(X : PowerSeries ℚ)*v^2-(1+(X : PowerSeries ℚ))*v+1=0 := by
  have eq := schroder_eq
  rw [show ee = 2*v-1 by linear_combination -two_v] at eq
  linear_combination -half*eq - (2*(X : PowerSeries ℚ)*v^2-(1+(X : PowerSeries ℚ))*v+1)*two_half

private noncomputable def ge (j : Nat) : (PowerSeries ℚ) := ee*v^j
private noncomputable def gu (j : Nat) : (PowerSeries ℚ) := (X : PowerSeries ℚ)*ee*ge j
private noncomputable def gs (j : Nat) : (PowerSeries ℚ) := gu 1*((1-2*(X : PowerSeries ℚ))*ge j-1)

private theorem ge_step (j : Nat) : ge j = 1+(X : PowerSeries ℚ)*T ge j := by
  induction j with
  | zero => simpa [ge,T] using (show ee = 1+(X : PowerSeries ℚ)*(2*(ee*v)) by linear_combination e_inv)
  | succ j ih =>
    simp only [T, sum_range_succ, ge, pow_succ] at *
    linear_combination ih - (ee*v^j)*v_quad

private theorem gu_step (j : Nat) : gu j = (X : PowerSeries ℚ)*(2*gu (j+1)+ge j) := by
  simp only [gu,ge,pow_succ]
  linear_combination ((X : PowerSeries ℚ)*ee*v^j)*e_inv

private theorem gs_step (j : Nat) : gs j = (X : PowerSeries ℚ)*(T gs j + j*gu 1) := by
  have eq : T gs j = gu 1*(1-2*(X : PowerSeries ℚ))*T ge j - (j+2)*gu 1 := by
    simp [T, gs, mul_sub, ←mul_assoc, sum_sub_distrib, ←mul_sum, nsmul_eq_mul]; ring
  rw [eq]; unfold gs
  linear_combination gu 1*(1-2*(X : PowerSeries ℚ))*ge_step j

private theorem coeff_nat (n j : Nat) (f : (PowerSeries ℚ)) : coeff n ((j:(PowerSeries ℚ))*f) = (j:ℚ)*coeff n f := by
  simpa [nsmul_eq_mul] using map_nsmul (coeff (R:=ℚ) n) j f

private theorem coefficients (n j : Nat) : coeff n (ge j) = E n (j+2) ∧
    coeff n (gu j) = U n j ∧ coeff n (gs j) = S n j := by
  induction n generalizing j with
  | zero =>
    constructor
    · rw [ge_step]; simp [E]
    constructor
    · rw [gu_step]; simp [U]
    · rw [gs_step]; simp [S,F]
  | succ n ih =>
    have ihE (i : Nat) := (ih i).1
    have ihU (i : Nat) := (ih i).2.1
    have ihS (i : Nat) := (ih i).2.2
    constructor
    · rw [ge_step, e_step]; simp [coeff_one, coeff_succ_X_mul,T,two_mul,ihE]
    constructor
    · rw [gu_step]; simp [coeff_succ_X_mul,two_mul,U,ihE,ihU]
    · rw [gs_step,s_step]; simp [coeff_succ_X_mul,coeff_nat,T,two_mul,ihS,ihU]

noncomputable def generatingSeries : (PowerSeries ℚ) := PowerSeries.mk fun n => (actual n : ℚ)

private theorem counting_identity : 2*generatingSeries = (X : PowerSeries ℚ)^2*v*ee^2*((1-2*(X : PowerSeries ℚ))*ee-1) := by
  have marked : 2*generatingSeries = (X : PowerSeries ℚ)*gs 0 := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [two_mul,generatingSeries,actual_zero]
    | succ n =>
      rw [two_mul,map_add,coeff_succ_X_mul,(coefficients n 0).2.2, root_symmetric]
      simp [generatingSeries, actual_succ, two_mul]
  rw [marked]; simp [gs,gu,ge]; ring

noncomputable def radical : (PowerSeries ℚ) := 1+(X : PowerSeries ℚ)-4*(X : PowerSeries ℚ)*v

theorem radical_spec : radical^2 = 1-6*(X : PowerSeries ℚ)+(X : PowerSeries ℚ)^2 ∧ coeff 0 radical = 1 := by
  constructor
  · unfold radical; linear_combination 8*(X : PowerSeries ℚ)*v_quad
  · simp [radical]

theorem generating_function_and_recurrences :
    8*(X : PowerSeries ℚ)^2*generatingSeries = OMA.S_oeis_a224292.P (X : PowerSeries ℚ) - OMA.S_oeis_a224292.Q (X : PowerSeries ℚ)*radical ∧
    ∀ n : Nat, 3 ≤ n →
      OMA.S_oeis_a224292.L₁ n (actual n) (actual (n-1)) (actual (n-2)) (actual (n-3)) = 0 ∧
      OMA.S_oeis_a224292.L₂ n (actual n) (actual (n-1)) (actual (n-2)) = 0 := by
  simpa [generatingSeries] using A224292.fromCountingSeries generatingSeries radical v ee
    radical_spec.1 radical_spec.2 (by unfold radical; ring) e_inv counting_identity

theorem radical_unique (d : (PowerSeries ℚ)) (hd : d^2 = 1-6*(X : PowerSeries ℚ)+(X : PowerSeries ℚ)^2) (h0 : coeff 0 d = 1) :
    d = radical := by
  have sq := hd.trans radical_spec.1.symm
  have prod : (d-radical)*(d+radical)=0 := by linear_combination sq
  rcases mul_eq_zero.mp prod with same|opp
  · exact sub_eq_zero.mp same
  · have atZero := congrArg (coeff (R:=ℚ) 0) opp
    rw [map_add, h0, radical_spec.2, map_zero] at atZero
    norm_num at atZero

theorem initial_counts : (List.range 7).map actual = [0,0,0,0,1,10,71] := by
  change [actual 0, actual (0+1), actual (1+1), actual (2+1), actual (3+1),
    actual (4+1), actual (5+1)] = _
  simp only [actual_zero, actual_succ]
  decide


end A224292.Counts

theorem OMA.solution : type_of% @OMA.S_oeis_a224292.main := by
  obtain ⟨gf, rec⟩ := A224292.Counts.generating_function_and_recurrences
  exact ⟨⟨_, A224292.Counts.radical_spec.1, A224292.Counts.radical_spec.2, gf⟩, rec⟩
