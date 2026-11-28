import OMAStatements.S_oeis_a238822

namespace A238822

abbrev Triple := ℕ × ℕ × ℕ

def Window (n : ℕ) (t : Triple) : Prop :=
  n ≤ t.1 + t.2.1 ∧ t.1 + t.2.1 ≤ 2*n ∧
  n ≤ t.2.1 + t.2.2 ∧ t.2.1 + t.2.2 ≤ 2*n ∧
  n ≤ t.2.2 + t.1 ∧ t.2.2 + t.1 ≤ 2*n

abbrev All (n : ℕ) := {t : Triple // Window n t}
abbrev Box (h : ℕ) := Fin (2*h+2) × Fin (2*h+2) × Fin (h+1)

private def pack (h : ℕ) (t : All (2*h+1)) : Box h := by
  rcases t with ⟨⟨a,b,c⟩,H⟩
  simp [Window] at H
  exact (⟨a+b-(2*h+1), by omega⟩, ⟨b+c-(2*h+1), by omega⟩,
    ⟨(c+a-(2*h+1))/2, by omega⟩)

private def unpack (h : ℕ) (p : Box h) : All (2*h+1) := by
  rcases p with ⟨⟨x,hx⟩,⟨y,hy⟩,⟨w,hw⟩⟩
  let n := 2*h+1
  let z := 2*w + (n+x+y)%2
  refine ⟨⟨(n+x+z-y)/2,(n+x+y-z)/2,(n+y+z-x)/2⟩, ?_⟩
  simp [Window,n,z]
  omega

private def cubeEquiv (h : ℕ) : All (2*h+1) ≃ Box h where
  toFun := pack h
  invFun := unpack h
  left_inv := by
    rintro ⟨⟨a,b,c⟩,H⟩
    simp [Window] at H
    apply Subtype.ext
    simp [pack, unpack, Prod.ext_iff]
    omega
  right_inv := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩,⟨w,hw⟩⟩
    simp [pack, unpack, Prod.ext_iff, Fin.ext_iff]
    omega

theorem augmented_count (h : ℕ) :
    Nat.card (All (2*h+1)) = (2*h+2)^2*(h+1) := by
  rw [Nat.card_congr (cubeEquiv h)]
  simp
  ring

instance (h : ℕ) : Finite (All (2*h+1)) :=
  Finite.of_equiv (Box h) (cubeEquiv h).symm

def Tangent (t : Triple) : Prop := t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0

private def tangentEquiv (n : ℕ) (hn : 0 < n) :
    Fin 3 ≃ {t : All n // Tangent t.1} where
  toFun k := by
    refine ⟨⟨if k = 0 then (0,n,n) else if k = 1 then (n,0,n) else (n,n,0), ?_⟩, ?_⟩
    all_goals split_ifs <;> simp [Window,Tangent] <;> omega
  invFun t := if t.1.1.1 = 0 then 0 else if t.1.1.2.1 = 0 then 1 else 2
  left_inv := by intro k; fin_cases k <;> simp [Nat.ne_of_gt hn]
  right_inv := by
    rintro ⟨⟨⟨a,b,c⟩,H⟩,T⟩
    simp [Window] at H
    simp [Tangent] at T
    apply Subtype.ext
    apply Subtype.ext
    dsimp
    split_ifs <;> simp_all [Prod.ext_iff] <;> omega

theorem pairwise_count (h : ℕ) :
    Nat.card {t : All (2*h+1) // ¬ Tangent t.1} = (2*h+2)^2*(h+1)-3 := by
  classical
  have H := Nat.card_congr (Equiv.sumCompl fun t : All (2*h+1) => Tangent t.1)
  rw [Nat.card_sum, ← Nat.card_congr (tangentEquiv _ (by omega)), Nat.card_fin,
    augmented_count] at H
  omega

def radial (n c v : ℕ) : ℕ := min (v-c + (c-v)) (3*n - (v-c + (c-v)))

def atVertex (n v : ℕ) : Triple := (radial n 0 v, radial n n v, radial n (2*n) v)

def CommonVertex (n : ℕ) (t : Triple) : Prop :=
  ∃ v : Fin (3*n), t = atVertex n v

theorem radial_zero (n v : ℕ) (hv : v < 3*n) :
    radial n 0 v = if 2*v ≤ 3*n then v else 3*n-v := by
  simp [radial]
  split <;> omega

theorem radial_next (n v : ℕ) (hv : v < 3*n) :
    radial n n v = if v ≤ n then n-v else if 2*v ≤ 5*n then v-n else 4*n-v := by
  simp [radial]
  split_ifs <;> omega

theorem radial_last (n v : ℕ) (hv : v < 3*n) :
    radial n (2*n) v = if 2*v ≤ n then n+v else if v ≤ 2*n then 2*n-v else v-2*n := by
  simp [radial]
  split_ifs <;> omega

theorem vertex_window (n : ℕ) (v : Fin (3*n)) : Window n (atVertex n v) := by
  have hv := v.isLt
  simp [Window, atVertex, radial_zero n _ hv, radial_next n _ hv, radial_last n _ hv]
  split_ifs <;> omega

private theorem vertex_inj (n : ℕ) : Function.Injective (fun v : Fin (3*n) => atVertex n v) := by
  intro ⟨v,hv⟩ ⟨w,hw⟩ H
  apply Fin.ext
  change v = w
  simp only [atVertex, Prod.mk.injEq, radial_zero n _ hv, radial_zero n _ hw,
    radial_next n _ hv, radial_next n _ hw] at H
  split_ifs at H <;> omega

private noncomputable def vertexEquiv (n : ℕ) : Fin (3*n) ≃ {t : All n // CommonVertex n t.1} :=
  Equiv.ofBijective (fun v => ⟨⟨atVertex n v, vertex_window n v⟩, v, rfl⟩) (by
    constructor
    · exact fun _ _ e => vertex_inj n (congrArg (fun t => t.1.1) e)
    · intro t
      obtain ⟨v,hv⟩ := t.2
      exact ⟨v, Subtype.ext (Subtype.ext hv.symm)⟩)

theorem endpoint_count (h : ℕ) :
    Nat.card {t : All (2*h+1) // ¬ CommonVertex (2*h+1) t.1} =
      (2*h+2)^2*(h+1)-3*(2*h+1) := by
  classical
  have H := Nat.card_congr (Equiv.sumCompl fun t : All (2*h+1) => CommonVertex (2*h+1) t.1)
  rw [Nat.card_sum, ← Nat.card_congr (vertexEquiv _), Nat.card_fin, augmented_count] at H
  omega

end A238822

namespace A238822

open OMA.S_oeis_a238822 (angle offset)
def Concurrent (n : ℕ) (t : Triple) : Prop :=
  offset n t.1 + offset n t.2.1 + offset n t.2.2 = 0

theorem turn (n : ℕ) (hn : 0 < n) :
    angle n * (3*n) = 2*Real.pi := by
  unfold angle
  field_simp

private theorem fold_cos (n c v : ℕ) (hn : 0 < n) (hc : c < 3*n) (hv : v < 3*n) :
    offset n (radial n c v) = Real.cos (angle n * ((v:ℝ)-c)) := by
  let d := v-c+(c-v)
  have hd : d ≤ 3*n := by dsimp [d]; omega
  have e : Real.cos (angle n * d) = Real.cos (angle n * ((v:ℝ)-c)) := by
    by_cases h : c ≤ v
    · simp [d, Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    · have h' : v ≤ c := by omega
      rw [show angle n*((v:ℝ)-c) = -(angle n*((c:ℝ)-v)) by ring, Real.cos_neg]
      simp [d, Nat.sub_eq_zero_of_le h', Nat.cast_sub h']
  change Real.cos (angle n * (min d (3*n-d) : ℕ)) = _
  by_cases h : d ≤ 3*n-d
  · rwa [min_eq_left h]
  · rw [min_eq_right (by omega), Nat.cast_sub hd, Nat.cast_mul, Nat.cast_ofNat,
      mul_sub, turn n hn, Real.cos_two_pi_sub, e]

theorem vertex_concurrent (n : ℕ) (hn : 0 < n) (v : Fin (3*n)) :
    Concurrent n (atVertex n v) := by
  have hc : angle n*n = 2*Real.pi/3 := by linarith [turn n hn]
  have h2 : Real.cos (2*Real.pi/3) = -1/2 := by
    rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  simp only [Concurrent,atVertex, fold_cos n _ _ hn (by omega : 0 < 3*n) v.isLt,
    fold_cos n _ _ hn (by omega : n < 3*n) v.isLt,
    fold_cos n _ _ hn (by omega : 2*n < 3*n) v.isLt,
    Nat.cast_zero,sub_zero,Nat.cast_mul,Nat.cast_ofNat,mul_sub,hc]
  rw [show angle n*(2*n) = 2*(2*Real.pi/3) by linarith [hc]]
  rw [show angle n*↑(v:ℕ)-2*(2*Real.pi/3) = (angle n*↑(v:ℕ)+2*Real.pi/3)-2*Real.pi by ring,
    Real.cos_sub_two_pi, Real.cos_add, Real.cos_sub, h2]
  ring

private theorem doubles {N : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z N) (ho : Odd N)
    (P : Polynomial ℤ) (H : (Polynomial.aeval z) P = 0) :
    (Polynomial.aeval (z^2)) P = 0 := by
  have hN : 0 < N := by obtain ⟨k,hk⟩ := ho; omega
  have hz' := hz.pow_of_coprime 2 (Nat.coprime_two_left.mpr ho)
  apply Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero _ (minpoly.aeval ℤ (z^2))
  rw [← Polynomial.cyclotomic_eq_minpoly hz' hN, Polynomial.cyclotomic_eq_minpoly hz hN]
  exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hN) H

private theorem exp_pair (x : ℝ) :
    Complex.exp ((x:ℂ)*Complex.I) + Complex.exp (-((x:ℂ)*Complex.I)) =
      2 * (Real.cos x : ℂ) := by
  rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos]
  ring

private theorem double_concurrent (h : ℕ) (t : All (2*h+1)) (H : Concurrent (2*h+1) t.1) :
    Real.cos (2*(angle (2*h+1)*t.1.1)) + Real.cos (2*(angle (2*h+1)*t.1.2.1)) +
    Real.cos (2*(angle (2*h+1)*t.1.2.2)) = 0 := by
  let n := 2*h+1
  let N := 3*n
  let θ := angle n
  let z := Complex.exp ((θ:ℂ)*Complex.I)
  have hn : 0 < n := by dsimp [n]; omega
  have hN : 0 < N := by dsimp [N]; omega
  have hz : IsPrimitiveRoot z N := by
    convert! Complex.isPrimitiveRoot_exp N (by omega) using 2
    dsimp [θ,angle,N]
    push_cast
    ring
  have zpow (i : ℕ) : z^i = Complex.exp (((θ*i:ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have zneg (i : ℕ) (hi : i ≤ N) : z^(N-i) = (z^i)⁻¹ := by
    have hzi : z^i ≠ 0 := pow_ne_zero _ (hz.ne_zero (by omega))
    apply (mul_left_inj' hzi).mp
    rw [inv_mul_cancel₀ hzi]
    rw [← pow_add, Nat.sub_add_cancel hi, hz.pow_eq_one]
  let P (i : ℕ) : Polynomial ℤ := Polynomial.X^i + Polynomial.X^(N-i)
  have pair (i : ℕ) (hi : i ≤ N) : Polynomial.aeval z (P i) = 2*(Real.cos (θ*i):ℂ) := by
    simp only [P,map_add,map_pow,Polynomial.aeval_X,zneg i hi,zpow,← Complex.exp_neg]
    exact exp_pair _
  have pair₂ (i : ℕ) (hi : i ≤ N) : Polynomial.aeval (z^2) (P i) = 2*(Real.cos (2*(θ*i)):ℂ) := by
    simp only [P,map_add,map_pow,Polynomial.aeval_X]
    rw [pow_right_comm z 2 i, pow_right_comm z 2 (N-i), zneg i hi, zpow,
      ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    convert! exp_pair (2*(θ*i)) using 2 <;> push_cast <;> ring_nf
  obtain ⟨⟨a,b,c⟩,hw⟩ := t
  change Window n (a,b,c) at hw
  simp [Window] at hw
  have ha : a ≤ N := by dsimp [N]; omega
  have hb : b ≤ N := by dsimp [N]; omega
  have hc : c ≤ N := by dsimp [N]; omega
  have HH : (Real.cos (θ*a):ℂ) + (Real.cos (θ*b):ℂ) + (Real.cos (θ*c):ℂ) = 0 := by
    exact_mod_cast H
  have hp := doubles hz (show Odd N from ⟨3*h+1, by dsimp [N,n]; omega⟩) (P a+P b+P c) (by
    simp only [map_add,pair a ha,pair b hb,pair c hc]
    linear_combination 2*HH)
  simp only [map_add,pair₂ a ha,pair₂ b hb,pair₂ c hc] at hp
  change Real.cos (2*(θ*a)) + Real.cos (2*(θ*b)) + Real.cos (2*(θ*c)) = 0
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_zero]
  linear_combination hp/2

private theorem offset_inj {n i j : ℕ} (hn : 0 < n) (hi : 2*i ≤ 3*n) (hj : 2*j ≤ 3*n)
    (H : offset n i = offset n j) : i = j := by
  have ht : 0 < angle n := by unfold angle; positivity
  have hturn := turn n hn
  have bound (k : ℕ) (hk : 2*k ≤ 3*n) : angle n * k ∈ Set.Icc 0 Real.pi := by
    have : (2:ℝ)*k ≤ 3*n := by exact_mod_cast hk
    constructor
    · positivity
    · nlinarith [mul_nonneg ht.le (sub_nonneg.mpr this)]
  have e := Real.strictAntiOn_cos.injOn (bound i hi) (bound j hj) H
  exact_mod_cast (mul_right_inj' ht.ne').mp e

private theorem mirror (n : ℕ) (v : Fin (3*n)) :
    ∃ w : Fin (3*n), atVertex n w = ((atVertex n v).1,(atVertex n v).2.2,(atVertex n v).2.1) := by
  obtain ⟨v,hv⟩ := v
  by_cases h : v = 0
  · subst v
    exact ⟨⟨0,hv⟩, by simp [atVertex,radial,Prod.ext_iff]; omega⟩
  · have hw : 3*n-v < 3*n := by omega
    refine ⟨⟨3*n-v,hw⟩,?_⟩
    simp only [atVertex, Prod.mk.injEq,radial_zero n _ hv,radial_zero n _ hw,
      radial_next n _ hv,radial_next n _ hw,radial_last n _ hv,radial_last n _ hw]
    split_ifs <;> omega

theorem squares (h : ℕ) (t : All (2*h+1)) (H : Concurrent (2*h+1) t.1) :
    2*((offset (2*h+1) t.1.1)^2+(offset (2*h+1) t.1.2.1)^2+
      (offset (2*h+1) t.1.2.2)^2) = 3 := by
  have e := double_concurrent h t H
  simp only [Real.cos_two_mul] at e
  unfold offset
  linarith

private theorem unordered_pair {a b c B C : ℝ} (h1 : a+b+c=0) (h2 : a+B+C=0)
    (h3 : 2*(a^2+b^2+c^2)=3) (h4 : 2*(a^2+B^2+C^2)=3) :
    b=B ∧ c=C ∨ b=C ∧ c=B := by
  have P : (b-B)*(b-C) = 0 := by
    have e : c = B+C-b := by linarith
    rw [e] at h3
    linear_combination (h3-h4)/4
  rcases mul_eq_zero.mp P with H|H
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem concurrent_iff_vertex (h : ℕ) (t : All (2*h+1)) :
    Concurrent (2*h+1) t.1 ↔ CommonVertex (2*h+1) t.1 := by
  let n := 2*h+1
  have hn : 0 < n := by dsimp [n]; omega
  constructor
  · intro H
    obtain ⟨⟨a,b,c⟩,hw⟩ := t
    change Window n (a,b,c) at hw
    have bounds := hw
    simp [Window] at bounds
    have ha : a < 3*n := by omega
    let v : Fin (3*n) := ⟨a,ha⟩
    let u : All n := ⟨atVertex n v,vertex_window n v⟩
    have hu := vertex_concurrent n hn v
    have e₁ : u.1.1 = a := by
      change radial n 0 a = a
      rw [radial_zero _ _ ha, if_pos (by omega)]
    have Hu : offset n a + offset n u.1.2.1 + offset n u.1.2.2 = 0 := by
      change offset n u.1.1 + offset n u.1.2.1 + offset n u.1.2.2 = 0 at hu
      rwa [e₁] at hu
    have sq := squares h ⟨(a,b,c),hw⟩ H
    have squ := squares h u hu
    change 2*((offset n u.1.1)^2+_+_) = 3 at squ
    rw [e₁] at squ
    have ub := u.2
    unfold Window at ub
    rw [e₁] at ub
    have un := unordered_pair (a := offset n a) (b := offset n b) (c := offset n c)
      (B := offset n u.1.2.1) (C := offset n u.1.2.2) H Hu sq squ
    have inj (i j : ℕ) (hi : 2*i ≤ 3*n) (hj : 2*j ≤ 3*n) := @offset_inj n i j hn hi hj
    rcases un with ⟨B,C⟩|⟨B,C⟩
    · exact ⟨v, Prod.ext e₁.symm (Prod.ext
        (inj b u.1.2.1 (by omega) (by omega) B) (inj c u.1.2.2 (by omega) (by omega) C))⟩
    · obtain ⟨w,hw'⟩ := mirror n v
      refine ⟨w, ?_⟩
      rw [hw']
      exact Prod.ext e₁.symm (Prod.ext
        (inj b u.1.2.2 (by omega) (by omega) B) (inj c u.1.2.1 (by omega) (by omega) C))
  · rintro ⟨v,hv⟩
    rw [hv]
    exact vertex_concurrent n hn v

end A238822

namespace A238822
open OMA.S_oeis_a238822 (angle offset frame chord isTriangle triangleCount)

private def inside (x y : ℝ) : Prop := 2*(x^2+y^2+(x+y)^2) ≤ 3

private theorem frame_norm (n g : ℕ) (p : ℝ × ℝ) :
    2*((frame n g p).1^2+(frame n g p).2^2+((frame n g p).1+(frame n g p).2)^2) =
      3*(p.1^2+p.2^2) := by
  let θ := angle n*g
  let x := Real.cos θ*p.1 + Real.sin θ*p.2
  let y := -Real.sin θ*p.1 + Real.cos θ*p.2
  have hrot : x^2+y^2 = p.1^2+p.2^2 := by
    dsimp [x,y]
    linear_combination (p.1^2+p.2^2)*Real.sin_sq_add_cos_sq θ
  change 2*(x^2+((-x+Real.sqrt 3*y)/2)^2+(x+(-x+Real.sqrt 3*y)/2)^2) = _
  linear_combination 3*hrot + y^2*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private theorem frame_surj (n g : ℕ) (x y : ℝ) : ∃ p, frame n g p = (x,y) := by
  let θ := angle n*g
  let z := Real.sqrt 3 * (2*y+x)/3
  let a := Real.cos θ*x - Real.sin θ*z
  let b := Real.sin θ*x + Real.cos θ*z
  have hrot1 : Real.cos θ*a + Real.sin θ*b = x := by
    dsimp [a,b]; linear_combination x*Real.sin_sq_add_cos_sq θ
  have hrot2 : -Real.sin θ*a + Real.cos θ*b = z := by
    dsimp [a,b]; linear_combination z*Real.sin_sq_add_cos_sq θ
  refine ⟨(a,b), ?_⟩
  change (_,_) = (x,y)
  change (Real.cos θ*a+Real.sin θ*b, (-(Real.cos θ*a+Real.sin θ*b)+
    Real.sqrt 3*(-Real.sin θ*a+Real.cos θ*b))/2) = (x,y)
  rw [hrot1,hrot2,Prod.mk.injEq]
  refine ⟨rfl,?_⟩
  dsimp [z]
  linear_combination (2*y+x)/6*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private theorem in_disk (n g : ℕ) (p : ℝ × ℝ) :
    p.1^2+p.2^2 ≤ 1 ↔ inside (frame n g p).1 (frame n g p).2 := by
  unfold inside
  rw [frame_norm]
  constructor <;> intro h <;> linarith

private theorem intersections (n g a b c : ℕ) :
    let A := chord n g 0 a
    let B := chord n g 1 b
    let C := chord n g 2 c
    let x := offset n a
    let y := offset n b
    let z := offset n c
    ((A ∩ B).Nonempty ↔ inside x y) ∧ ((B ∩ C).Nonempty ↔ inside y z) ∧
    ((C ∩ A).Nonempty ↔ inside z x) ∧
    ((A ∩ B ∩ C).Nonempty ↔ inside x y ∧ x+y+z=0) := by
  let x := offset n a
  let y := offset n b
  let z := offset n c
  have A (p : ℝ × ℝ) : p ∈ chord n g 0 a ↔ inside (frame n g p).1 (frame n g p).2 ∧
      (frame n g p).1=x := by simp [chord, in_disk n g]; intro _; rfl
  have B (p : ℝ × ℝ) : p ∈ chord n g 1 b ↔ inside (frame n g p).1 (frame n g p).2 ∧
      (frame n g p).2=y := by simp [chord, in_disk n g]; intro _; rfl
  have C (p : ℝ × ℝ) : p ∈ chord n g 2 c ↔ inside (frame n g p).1 (frame n g p).2 ∧
      -(frame n g p).1-(frame n g p).2=z := by simp [chord, in_disk n g]; intro _; rfl
  dsimp only
  simp only [Set.Nonempty, Set.mem_inter_iff, A,B,C]
  constructor
  · constructor
    · rintro ⟨p,⟨hd,e⟩,_,f⟩; rwa [e,f] at hd
    · intro hd
      obtain ⟨p,e⟩ := frame_surj n g x y
      refine ⟨p,?_⟩
      rw [e]
      exact ⟨⟨hd,rfl⟩,hd,rfl⟩
  constructor
  · constructor
    · rintro ⟨p,⟨hd,e⟩,_,f⟩
      change inside y z
      rw [←e,←f]
      unfold inside at hd ⊢
      linarith
    · intro hd
      obtain ⟨p,e⟩ := frame_surj n g (-y-z) y
      refine ⟨p,?_⟩
      rw [e]
      simp only
      have H : inside (-y-z) y := by unfold inside at *; linarith
      exact ⟨⟨H,trivial⟩,H,by ring⟩
  constructor
  · constructor
    · rintro ⟨p,⟨hd,e⟩,_,f⟩
      change inside z x
      rw [←e,←f]
      unfold inside at hd ⊢
      linarith
    · intro hd
      obtain ⟨p,e⟩ := frame_surj n g x (-z-x)
      refine ⟨p,?_⟩
      rw [e]
      simp only
      have H : inside x (-z-x) := by unfold inside at *; linarith
      exact ⟨⟨H,by ring⟩,H,trivial⟩
  · constructor
    · rintro ⟨p,⟨⟨hd,e⟩,_,f⟩,_,k⟩
      change inside x y ∧ x+y+z=0
      rw [e,f] at hd k
      exact ⟨hd,by linarith⟩
    · rintro ⟨hd,k⟩
      change x+y+z=0 at k
      obtain ⟨p,e⟩ := frame_surj n g x y
      refine ⟨p,?_⟩
      rw [e]; simp only
      exact ⟨⟨⟨hd,trivial⟩,hd,trivial⟩,hd,by linarith⟩

private theorem offset_le {n i j : ℕ} (hn : 0 < n) (hi : 2*i ≤ 3*n) (hj : 2*j ≤ 3*n) :
    offset n i ≤ offset n j ↔ j ≤ i := by
  have ht : 0 < angle n := by unfold angle; positivity
  have hturn := turn n hn
  have bound (k : ℕ) (hk : 2*k ≤ 3*n) : angle n * k ∈ Set.Icc 0 Real.pi := by
    have : (2:ℝ)*k ≤ 3*n := by exact_mod_cast hk
    constructor
    · positivity
    · nlinarith [mul_nonneg ht.le (sub_nonneg.mpr this)]
  change Real.cos (angle n*i) ≤ Real.cos (angle n*j) ↔ _
  rw [Real.strictAntiOn_cos.le_iff_ge (bound i hi) (bound j hj), mul_le_mul_iff_right₀ ht]
  exact_mod_cast Iff.rfl

private theorem pairTest (h i j : ℕ) (hi : 2*i < 3*(2*h+1)) (hj : 2*j < 3*(2*h+1)) :
    inside (offset (2*h+1) i) (offset (2*h+1) j) ↔
      2*h+1 ≤ i+j ∧ i+j ≤ 2*(2*h+1) ∧ i ≤ j+(2*h+1) ∧ j ≤ i+(2*h+1) := by
  let n := 2*h+1
  have hn : 0 < n := by dsimp [n]; omega
  have hi' : i < 3*n := by dsimp [n]; omega
  let v : Fin (3*n) := ⟨i,hi'⟩
  let b := radial n n i
  let c := radial n (2*n) i
  have e₁ : radial n 0 i = i := by rw [radial_zero _ _ hi',if_pos (by dsimp [n]; omega)]
  have hw := vertex_window n v
  change Window n (radial n 0 i,b,c) at hw
  rw [e₁] at hw
  have bounds := hw
  simp [Window] at bounds
  have H := vertex_concurrent n hn v
  change offset n (radial n 0 i) + offset n b + offset n c = 0 at H
  rw [e₁] at H
  have Q := squares h ⟨(i,b,c),hw⟩ H
  change 2*((offset n i)^2+(offset n b)^2+(offset n c)^2)=3 at Q
  have e : offset n i = -offset n b - offset n c := by linarith
  have q : 2*((offset n i)^2+(offset n j)^2+(offset n i+offset n j)^2)-3 =
      4*((offset n j-offset n b)*(offset n j-offset n c)) := by
    rw [e] at Q ⊢
    linear_combination Q
  change inside (offset n i) (offset n j) ↔ _
  unfold inside
  rw [← sub_nonpos, q, show ∀ u : ℝ, 4*u ≤ 0 ↔ u ≤ 0 by intro u; constructor <;> intro H <;> linarith,
    mul_nonpos_iff]
  simp only [sub_nonneg,sub_nonpos]
  rw [offset_le hn (i:=j) (j:=b) (by omega) (by omega),
    offset_le hn (i:=c) (j:=j) (by omega) (by omega),
    offset_le hn (i:=b) (j:=j) (by omega) (by omega),
    offset_le hn (i:=j) (j:=c) (by omega) (by omega)]
  dsimp [b,c]
  rw [radial_next n i hi',radial_last n i hi']
  dsimp [n]
  split_ifs <;> omega

private theorem tangent_vertex (n : ℕ) (hn : 0 < n) (t : All n) (ht : Tangent t.1) :
    CommonVertex n t.1 := by
  obtain ⟨⟨a,b,c⟩,hw⟩ := t
  simp [Window] at hw
  change a=0 ∨ b=0 ∨ c=0 at ht
  rcases ht with h|h|h
  · refine ⟨⟨0,by omega⟩,?_⟩
    simp [atVertex,radial, Prod.ext_iff]; omega
  · refine ⟨⟨n,by omega⟩,?_⟩
    simp [atVertex,radial, Prod.ext_iff]; omega
  · refine ⟨⟨2*n,by omega⟩,?_⟩
    simp [atVertex,radial, Prod.ext_iff]; omega

private theorem triangle_iff (h g : ℕ) (t : Triple) :
    isTriangle (2*h+1) g t ↔ Window (2*h+1) t ∧ ¬ CommonVertex (2*h+1) t := by
  let n := 2*h+1
  obtain ⟨a,b,c⟩ := t
  obtain ⟨hAB,hBC,hCA,hABC⟩ := intersections (2*h+1) g a b c
  simp only [isTriangle,hAB,hBC,hCA,hABC]
  constructor
  · rintro ⟨_,ha,_,hb,_,hc,A,B,C,D⟩
    have aa := (pairTest h a b ha hb).mp A
    have bb := (pairTest h b c hb hc).mp B
    have cc := (pairTest h c a hc ha).mp C
    have hw : Window n (a,b,c) := ⟨aa.1,aa.2.1,bb.1,bb.2.1,cc.1,cc.2.1⟩
    exact ⟨hw, fun cv => D ⟨A,(concurrent_iff_vertex h ⟨_,hw⟩).mpr cv⟩⟩
  · rintro ⟨hw,hv⟩
    have ht : ¬Tangent (a,b,c) := fun ht => hv (tangent_vertex _ (by omega) ⟨_,hw⟩ ht)
    change ¬(a=0 ∨ b=0 ∨ c=0) at ht
    have bounds := hw
    simp [Window] at bounds
    have ha : 2*a < 3*n := by dsimp [n]; omega
    have hb : 2*b < 3*n := by dsimp [n]; omega
    have hc : 2*c < 3*n := by dsimp [n]; omega
    exact ⟨by omega,ha,by omega,hb,by omega,hc,
      (pairTest h a b ha hb).mpr (by omega),(pairTest h b c hb hc).mpr (by omega),
      (pairTest h c a hc ha).mpr (by omega),
      fun e => hv ((concurrent_iff_vertex h ⟨_,hw⟩).mp e.2)⟩

private def triangleEquiv (h : ℕ) :
    {s : Fin (2*h+1) × Triple // isTriangle (2*h+1) s.1 s.2} ≃
      Fin (2*h+1) × {t : All (2*h+1) // ¬ CommonVertex (2*h+1) t.1} where
  toFun s := (s.1.1, ⟨⟨s.1.2,((triangle_iff h _ _).mp s.2).1⟩,((triangle_iff h _ _).mp s.2).2⟩)
  invFun p := ⟨(p.1,p.2.1.1),(triangle_iff h _ _).mpr ⟨p.2.1.2,p.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem result (n : ℕ) (hn : Odd n) : triangleCount n = n*(n+1)^3/2-3*n^2 := by
  obtain ⟨h,rfl⟩ := hn
  unfold triangleCount
  rw [Nat.card_congr (triangleEquiv h), Nat.card_prod, Nat.card_fin, endpoint_count]
  rw [Nat.mul_sub]
  have e : (2*h+1)*(2*h+1+1)^3 = 2*((2*h+1)*((2*h+2)^2*(h+1))) := by ring
  rw [e,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  congr 1
  ring

end A238822

theorem OMA.solution : type_of% @OMA.S_oeis_a238822.main := A238822.result
