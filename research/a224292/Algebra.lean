import Mathlib

namespace A224292

def P {R : Type*} [CommRing R] (x : R) : R :=
  1 - 10*x + 29*x^2 - 24*x^3 + 4*x^4

def Q {R : Type*} [CommRing R] (x : R) : R :=
  1 - 7*x + 12*x^2 - 4*x^3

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
local notation "S" => PowerSeries ℚ
local notation "Xq" => (X : S)
local notation "c" => (coeff (R := ℚ))

private theorem coeff_scale (n j : ℕ) (f : S) :
    c n ((j : S)*f) = (j : ℚ)*c n f := by
  simpa [nsmul_eq_mul] using map_nsmul (c n) j f

private noncomputable def shift (j : ℕ) (f : S) : S := Xq^j*f

private theorem coeff_shift (n j : ℕ) (f : S) :
    c n (shift j f) = if j ≤ n then c (n-j) f else 0 := coeff_X_pow_mul' ..

private theorem sqrtODE (d : S) (hd : d^2 = 1-6*Xq+Xq^2) :
    derivative ℚ d - 6*shift 1 (derivative ℚ d) + shift 2 (derivative ℚ d)
      = shift 1 d - 3*d := by
  have der := congrArg (derivative ℚ) hd
  have dc : derivative ℚ (6:S) = 0 := by
    simpa only [map_ofNat] using (derivative_C (r := (6:ℚ)))
  simp [Derivation.leibniz, smul_eq_mul, dc] at der
  unfold shift
  apply mul_left_cancel₀ (show (2:S) ≠ 0 by
    intro h
    have hh : C (2 : ℚ) = C (0 : ℚ) := by simpa only [map_ofNat, map_zero] using h
    have := C_injective hh
    norm_num at this)
  linear_combination d*der - 2*(derivative ℚ d)*hd

theorem sqrtStep (d : S) (hd : d^2 = 1-6*Xq+Xq^2) (k : ℕ) :
    ((k:ℚ)+3)*c (k+3) d - (6*((k:ℚ)+3)-9)*c (k+2) d
      + ((k:ℚ)+3-3)*c (k+1) d = 0 := by
  have h := congrArg (c (k+2)) (sqrtODE d hd)
  simp [coeff_shift, coeff_derivative, show ∀ f:S, c (k+2) (6*f)=6*c (k+2) f from
    coeff_scale (k+2) 6, show ∀ f:S, c (k+2) (3*f)=3*c (k+2) f from
    coeff_scale (k+2) 3] at h
  linear_combination h

private theorem shiftedForm (a d : S) (ha : 8*Xq^2*a = P Xq - Q Xq*d) :
    8*shift 2 a = 1 - 10*shift 1 1 + 29*shift 2 1 - 24*shift 3 1 + 4*shift 4 1
      - d + 7*shift 1 d - 12*shift 2 d + 4*shift 3 d := by
  unfold P Q at ha
  unfold shift
  linear_combination ha

private theorem coeff_form (a d : S) (ha : 8*Xq^2*a = P Xq - Q Xq*d) (k : ℕ) :
    8*c (k+3) a = -c (k+5) d + 7*c (k+4) d - 12*c (k+3) d + 4*c (k+2) d := by
  have h := congrArg (c (k+5)) (shiftedForm a d ha)
  have ss (j : ℕ) (f : S) := coeff_scale (k+5) j f
  simp [show ∀ f:S, c (k+5) (8*f)=8*c (k+5) f from ss 8,
    show ∀ f:S, c (k+5) (10*f)=10*c (k+5) f from ss 10,
    show ∀ f:S, c (k+5) (29*f)=29*c (k+5) f from ss 29,
    show ∀ f:S, c (k+5) (24*f)=24*c (k+5) f from ss 24,
    show ∀ f:S, c (k+5) (4*f)=4*c (k+5) f from ss 4,
    show ∀ f:S, c (k+5) (7*f)=7*c (k+5) f from ss 7,
    show ∀ f:S, c (k+5) (12*f)=12*c (k+5) f from ss 12,
    coeff_shift, coeff_one] at h
  exact h

def L₁ (n u v w z : ℚ) : ℚ :=
  3*(n+2)*(n-4)*u - (17*n^2-58*n+75)*v - 3*(n^2-8*n+18)*w + (n-3)*(n-5)*z

def L₂ (n u v w : ℚ) : ℚ :=
  (n-4)*(n+2)*(14*n-37)*u - 6*(14*n^3-86*n^2+185*n-140)*v + (n-4)*(n-2)*(14*n-23)*w

private theorem recTail (a d : S) (hd : d^2 = 1-6*Xq+Xq^2)
    (ha : 8*Xq^2*a = P Xq - Q Xq*d) (k : ℕ) :
    L₁ (k+6) (c (k+6) a) (c (k+5) a) (c (k+4) a) (c (k+3) a) = 0 ∧
    L₂ (k+6) (c (k+6) a) (c (k+5) a) (c (k+4) a) = 0 := by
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

private theorem coeff_ofNat_mul (n j : ℕ) [j.AtLeastTwo] (f : S) :
    c n (OfNat.ofNat j * f) = (OfNat.ofNat j : ℚ) * c n f :=
  coeff_scale n j f

private theorem initial (a d : S) (hd : d^2 = 1-6*Xq+Xq^2) (h0 : c 0 d = 1)
    (ha : 8*Xq^2*a = P Xq - Q Xq*d) :
    c 0 a = 0 ∧ c 1 a = 0 ∧ c 2 a = 0 ∧ c 3 a = 0 ∧ c 4 a = 1 ∧ c 5 a = 10 := by
  have D0 := congrArg (c 0) (sqrtODE d hd)
  have D1 := congrArg (c 1) (sqrtODE d hd)
  have D2 := sqrtStep d hd 0
  have D3 := sqrtStep d hd 1
  have D4 := sqrtStep d hd 2
  have D5 := sqrtStep d hd 3
  have D6 := sqrtStep d hd 4
  have A0 := congrArg (c 2) (shiftedForm a d ha)
  have A1 := congrArg (c 3) (shiftedForm a d ha)
  have A2 := congrArg (c 4) (shiftedForm a d ha)
  have A3 := coeff_form a d ha 0
  have A4 := coeff_form a d ha 1
  have A5 := coeff_form a d ha 2
  simp only [map_sub, map_add, coeff_ofNat_mul (j:=3), coeff_ofNat_mul (j:=6),
    coeff_ofNat_mul (j:=8), coeff_ofNat_mul (j:=10), coeff_ofNat_mul (j:=29),
    coeff_ofNat_mul (j:=24), coeff_ofNat_mul (j:=4), coeff_ofNat_mul (j:=7),
    coeff_ofNat_mul (j:=12), coeff_shift, coeff_derivative, coeff_one] at D0 D1 A0 A1 A2
  norm_num [-coeff_zero_eq_constantCoeff] at D0 D1 D2 D3 D4 D5 D6 A0 A1 A2 A3 A4 A5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem recurrences (a d : S) (hd : d^2 = 1-6*Xq+Xq^2) (h0 : c 0 d = 1)
    (ha : 8*Xq^2*a = P Xq - Q Xq*d) (n : ℕ) (hn : 3 ≤ n) :
    L₁ n (c n a) (c (n-1) a) (c (n-2) a) (c (n-3) a) = 0 ∧
    L₂ n (c n a) (c (n-1) a) (c (n-2) a) = 0 := by
  by_cases ht : 6 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k+6 := ⟨n-6, by omega⟩
    simpa using recTail a d hd ha k
  · obtain ⟨hA0,hA1,hA2,hA3,hA4,hA5⟩ := initial a d hd h0 ha
    interval_cases n <;> norm_num [L₁, L₂, hA0, hA1, hA2, hA3, hA4, hA5]

theorem fromCountingSeries (a d v e : S) (hd : d^2 = 1-6*Xq+Xq^2)
    (h0 : c 0 d = 1) (hv : 4*Xq*v = 1+Xq-d) (he : e*(1-2*Xq*v) = 1)
    (ha : 2*a = Xq^2*v*e^2*((1-2*Xq)*e-1)) :
    8*Xq^2*a = P Xq - Q Xq*d ∧ ∀ n : ℕ, 3 ≤ n →
    L₁ n (c n a) (c (n-1) a) (c (n-2) a) (c (n-3) a) = 0 ∧
    L₂ n (c n a) (c (n-1) a) (c (n-2) a) = 0 := by
  let _ : CharZero S := (constantCoeff (R := ℚ)).charZero
  have h := closedForm Xq d v e a hd hv he ha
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

#print axioms A224292.fromCountingSeries
#print axioms A224292.transferConstant
