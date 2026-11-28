import OMAStatements.S_oeis_a234566


namespace GridAreaProof
open OMA.S_oeis_a234566

def delta (l m k : Line) := l.c*cross m k + m.c*cross k l + k.c*cross l m
def prodD (l m k : Line) := cross l m*cross m k*cross k l

theorem area_formula (l m k : Line) (h : cross l m ≠ 0) (i : cross m k ≠ 0) (j : cross k l ≠ 0) :
    area l m k = (delta l m k : ℚ)^2 / (2*|(prodD l m k : ℚ)|) := by
  have H : (cross l m : ℚ) ≠ 0 := by exact_mod_cast h
  have I : (cross m k : ℚ) ≠ 0 := by exact_mod_cast i
  have J : (cross k l : ℚ) ≠ 0 := by exact_mod_cast j
  unfold area triangleArea
  have eqn : ((meet m k).1-(meet l m).1)*((meet k l).2-(meet l m).2) -
      ((meet m k).2-(meet l m).2)*((meet k l).1-(meet l m).1) = (delta l m k : ℚ)^2/(prodD l m k : ℚ) := by
    unfold meet prodD
    push_cast
    field_simp [H,I,J]
    unfold delta cross; push_cast; ring
  rw [eqn, abs_div, abs_of_nonneg (sq_nonneg _)]
  ring

theorem finiteAreas (n : ℕ) : (areas n).Finite := by
  apply (Set.finite_range (fun t : Triple n => area (through t.1) (through t.2.1) (through t.2.2))).subset
  rintro v ⟨t,_,_,_,rfl,_⟩; exact ⟨t,rfl⟩

theorem componentBounds {n : ℕ} (s : Segment n) : |(through s).a| ≤ (n:ℤ)-1 ∧ |(through s).b| ≤ (n:ℤ)-1 := by
  rcases s with ⟨⟨a,b⟩,⟨c,d⟩⟩; simp only [through,abs_le]; have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; omega

theorem witnessOf {n : ℕ} (t : Triple n) (P : ℤ) (hp : 0 < P)
    (hd : |delta (through t.1) (through t.2.1) (through t.2.2)| = 1)
    (hP : |prodD (through t.1) (through t.2.1) (through t.2.2)| = P) :
    1/(2*(P : ℚ)) ∈ areas n := by
  let l := through t.1; let m := through t.2.1; let k := through t.2.2
  change |delta l m k| = 1 at hd; change |prodD l m k| = P at hP
  have hp' : (P:ℚ) > 0 := by exact_mod_cast hp
  have nz : prodD l m k ≠ 0 := by intro h; rw [h,abs_zero] at hP; omega
  obtain ⟨⟨h,i⟩,j⟩ := (mul_ne_zero_iff.mp nz) |>.imp_left mul_ne_zero_iff.mp
  refine ⟨t,h,i,j,?_,by positivity⟩
  change _ = area l m k
  rw [area_formula _ _ _ h i j, ← Int.cast_abs, hP]
  have hh : delta l m k = 1 ∨ delta l m k = -1 := by
    rcases le_total 0 (delta l m k) with h | h
    · rw [abs_of_nonneg h] at hd; omega
    · rw [abs_of_nonpos h] at hd; omega
  rcases hh with e | e <;> rw [e] <;> norm_num

end GridAreaProof

namespace GridAreaProof

private theorem vandOrdered {x y z : ℚ} (hx : -1 ≤ x) (hz : z ≤ 1) (hxy : x ≤ y) (hyz : y ≤ z) :
    |(y-x)*(z-y)*(x-z)| ≤ 2 := by
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hyz),
      abs_of_nonpos (sub_nonpos.mpr (hxy.trans hyz))]
  have h1 : (y-x)*(z-y) ≤ 1 := by nlinarith [sq_nonneg (2*y-x-z), mul_nonneg (by linarith : 0 ≤ 2-z+x) (by linarith : 0 ≤ 2+z-x)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1-(y-x)*(z-y)) (by linarith : 0 ≤ z-x)]

private theorem vand (x y z : ℚ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |(y-x)*(z-y)*(x-z)| ≤ 2 := by
  rw [abs_le] at hx hy hz
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;> rcases le_total x z with hxz | hzx
  · have e := vandOrdered hx.1 hz.2 hxy hyz
    rwa [show (y-x)*(z-y)*(x-z) = (y-x)*(z-y)*(x-z) by ring] at e
  · have e := vandOrdered hx.1 hz.2 hxy hyz
    rwa [show (y-x)*(z-y)*(x-z) = (y-x)*(z-y)*(x-z) by ring] at e
  · have e := vandOrdered hx.1 hy.2 hxz hzy
    rwa [← abs_neg ((z-x)*(y-z)*(x-y)), show -((z-x)*(y-z)*(x-y)) = (y-x)*(z-y)*(x-z) by ring] at e
  · have e := vandOrdered hz.1 hy.2 hzx hxy
    rwa [show (x-z)*(y-x)*(z-y) = (y-x)*(z-y)*(x-z) by ring] at e
  · have e := vandOrdered hy.1 hz.2 hyx hxz
    rwa [← abs_neg ((x-y)*(z-x)*(y-z)), show -((x-y)*(z-x)*(y-z)) = (y-x)*(z-y)*(x-z) by ring] at e
  · have e := vandOrdered hy.1 hx.2 hyz hzx
    rwa [show (z-y)*(x-z)*(y-x) = (y-x)*(z-y)*(x-z) by ring] at e
  · have e := vandOrdered hz.1 hx.2 hzy hyx
    rwa [← abs_neg ((y-z)*(x-y)*(z-x)), show -((y-z)*(x-y)*(z-x)) = (y-x)*(z-y)*(x-z) by ring] at e
  · have e := vandOrdered hz.1 hx.2 hzy hyx
    rwa [← abs_neg ((y-z)*(x-y)*(z-x)), show -((y-z)*(x-y)*(z-x)) = (y-x)*(z-y)*(x-z) by ring] at e

private theorem mixOrdered {x y z : ℚ} (hx : -1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |(y-x)*(1-x*z)*(1-y*z)| ≤ 2 := by
  have hp : x*z ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-x) hz]
  have hq : y*z ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-y) hz]
  have hr : -z ≤ x*z := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+x) hz]
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))]
  calc
    _ ≤ ((1+y)*(1+z))*(1-y*z) := by gcongr <;> linarith
    _ ≤ (2*(1+y*z))*(1-y*z) := by apply mul_le_mul_of_nonneg_right _ (by linarith); nlinarith [mul_nonneg (by linarith : 0 ≤ 1-y) (by linarith : 0 ≤ 1-z)]
    _ ≤ 2 := by nlinarith [sq_nonneg (y*z)]

private theorem mix (x y z : ℚ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |(y-x)*(1-x*z)*(1-y*z)| ≤ 2 := by
  rw [abs_le] at hx hy hz
  rcases le_total x y with h | h <;> rcases le_total 0 z with g | g
  · exact mixOrdered hx.1 h hy.2 g hz.2
  · convert mixOrdered (x := -y) (y := -x) (z := -z) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) using 1; ring_nf
  · have e := mixOrdered hy.1 h hx.2 g hz.2
    rwa [← abs_neg ((x-y)*(1-y*z)*(1-x*z)), show -((x-y)*(1-y*z)*(1-x*z)) = (y-x)*(1-x*z)*(1-y*z) by ring] at e
  · have e := mixOrdered (x := -x) (y := -y) (z := -z) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    rwa [← abs_neg _, show -((-y - -x)*(1- -x* -z)*(1- -y* -z)) = (y-x)*(1-x*z)*(1-y*z) by ring] at e

private theorem chart (a b N : ℚ) (ha : |a| ≤ N) (hb : |b| ≤ N) :
    ∃ (t x : ℚ), |t| ≤ N ∧ |x| ≤ 1 ∧ ((a=t ∧ b=t*x) ∨ (a=t*x ∧ b=t)) := by
  have side (u v : ℚ) (huv : |u| ≤ |v|) : ∃ x : ℚ, |x| ≤ 1 ∧ u = v*x := by
    by_cases hv : v = 0
    · subst v; simp at huv; exact ⟨0, by norm_num, by simp [huv]⟩
    · exact ⟨u/v, by rwa [abs_div, div_le_iff₀ (abs_pos.mpr hv), one_mul], by field_simp⟩
  rcases le_total |a| |b| with h|h
  · obtain ⟨x,hx,e⟩ := side a b h; exact ⟨b,x,hb,hx,Or.inr ⟨e,rfl⟩⟩
  · obtain ⟨x,hx,e⟩ := side b a h; exact ⟨a,x,ha,hx,Or.inl ⟨rfl,e⟩⟩


theorem sharpBound (a b c d e f N : ℚ) (ha : |a| ≤ N) (hb : |b| ≤ N)
    (hc : |c| ≤ N) (hd : |d| ≤ N) (he : |e| ≤ N) (hf : |f| ≤ N) :
    |(a*d-c*b)*(c*f-e*d)*(e*b-a*f)| ≤ 2*N^6 := by
  obtain ⟨u,x,hu,hx,hh⟩ := chart a b N ha hb
  obtain ⟨v,y,hv,hy,hi⟩ := chart c d N hc hd
  obtain ⟨w,z,hw,hz,hj⟩ := chart e f N he hf
  have scale : |u^2*v^2*w^2| ≤ N^6 := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, show N^6 = N^2*N^2*N^2 by ring]
    gcongr
  rcases hh with ⟨eq1,eq2⟩ | ⟨eq1,eq2⟩ <;> rcases hi with ⟨eq3,eq4⟩ | ⟨eq3,eq4⟩ <;> rcases hj with ⟨eq5,eq6⟩ | ⟨eq5,eq6⟩ <;> rw [eq1,eq2,eq3,eq4,eq5,eq6]
  · rw [show (u*(v*y)-v*(u*x))*(v*(w*z)-w*(v*y))*(w*(u*x)-u*(w*z)) = (u^2*v^2*w^2)*((y-x)*(z-y)*(x-z)) by ring, abs_mul, mul_comm (2 : ℚ)]
    exact mul_le_mul scale (vand x y z hx hy hz) (abs_nonneg _) (by positivity)
  · rw [show (u*(v*y)-v*(u*x))*(v*w-(w*z)*(v*y))*((w*z)*(u*x)-u*w) = (u^2*v^2*w^2)*(-((y-x)*(1-x*z)*(1-y*z))) by ring, abs_mul, abs_neg, mul_comm (2 : ℚ)]
    exact mul_le_mul scale (mix x y z hx hy hz) (abs_nonneg _) (by positivity)
  · rw [show (u*v-(v*y)*(u*x))*((v*y)*(w*z)-w*v)*(w*(u*x)-u*(w*z)) = (u^2*v^2*w^2)*(-((x-z)*(1-z*y)*(1-x*y))) by ring, abs_mul, abs_neg, mul_comm (2 : ℚ)]
    exact mul_le_mul scale (mix z x y hz hx hy) (abs_nonneg _) (by positivity)
  · rw [show (u*v-(v*y)*(u*x))*((v*y)*w-(w*z)*v)*((w*z)*(u*x)-u*w) = (u^2*v^2*w^2)*((z-y)*(1-y*x)*(1-z*x)) by ring, abs_mul, mul_comm (2 : ℚ)]
    exact mul_le_mul scale (mix y z x hy hz hx) (abs_nonneg _) (by positivity)
  · rw [show ((u*x)*(v*y)-v*u)*(v*(w*z)-w*(v*y))*(w*u-(u*x)*(w*z)) = (u^2*v^2*w^2)*(-((z-y)*(1-y*x)*(1-z*x))) by ring, abs_mul, abs_neg, mul_comm (2 : ℚ)]
    exact mul_le_mul scale (mix y z x hy hz hx) (abs_nonneg _) (by positivity)
  · rw [show ((u*x)*(v*y)-v*u)*(v*w-(w*z)*(v*y))*((w*z)*u-(u*x)*w) = (u^2*v^2*w^2)*((x-z)*(1-z*y)*(1-x*y)) by ring, abs_mul, mul_comm (2 : ℚ)]
    exact mul_le_mul scale (mix z x y hz hx hy) (abs_nonneg _) (by positivity)
  · rw [show ((u*x)*v-(v*y)*u)*((v*y)*(w*z)-w*v)*(w*u-(u*x)*(w*z)) = (u^2*v^2*w^2)*((y-x)*(1-x*z)*(1-y*z)) by ring, abs_mul, mul_comm (2 : ℚ)]
    exact mul_le_mul scale (mix x y z hx hy hz) (abs_nonneg _) (by positivity)
  · rw [show ((u*x)*v-(v*y)*u)*((v*y)*w-(w*z)*v)*((w*z)*u-(u*x)*w) = (u^2*v^2*w^2)*(-((y-x)*(z-y)*(x-z))) by ring, abs_mul, abs_neg, mul_comm (2 : ℚ)]
    exact mul_le_mul scale (vand x y z hx hy hz) (abs_nonneg _) (by positivity)

end GridAreaProof

namespace GridAreaProof
open OMA.S_oeis_a234566

private def offset (a : Fin 5) : ℤ := (a.val : ℤ)-2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem tinyBox : ∀ a b c d e f : Fin 5,
    let p := (offset a*offset d-offset c*offset b)*(offset c*offset f-offset e*offset d)*
             (offset e*offset b-offset a*offset f)
    |p| % 2 = 0 ∨ |p| ≤ 60 := by decide +kernel

theorem tinyBound (t : Triple 3) :
    let p := |prodD (through t.1) (through t.2.1) (through t.2.2)|
    p % 2 = 0 ∨ p ≤ 60 := by
  have box (v : ℤ) (h : |v| ≤ 2) : ∃ a : Fin 5, offset a = v := by
    rw [abs_le] at h
    exact ⟨⟨(v+2).toNat, by omega⟩, by dsimp [offset]; omega⟩
  obtain ⟨a,ha⟩ := box _ (componentBounds t.1).1
  obtain ⟨b,hb⟩ := box _ (componentBounds t.1).2
  obtain ⟨c,hc⟩ := box _ (componentBounds t.2.1).1
  obtain ⟨d,hd⟩ := box _ (componentBounds t.2.1).2
  obtain ⟨e,he⟩ := box _ (componentBounds t.2.2).1
  obtain ⟨f,hf⟩ := box _ (componentBounds t.2.2).2
  simpa only [ha,hb,hc,hd,he,hf,prodD,cross] using tinyBox a b c d e f

end GridAreaProof

namespace GridAreaProof
open OMA.S_oeis_a234566

private def oddTriple (n k : ℕ) (h : 2*k+9 ≤ n) : Triple n :=
  (((⟨0, by omega⟩, ⟨1, by omega⟩), (⟨2*k+8, by omega⟩,⟨2*k+8, by omega⟩)),
   ((⟨2*k+7, by omega⟩,⟨0, by omega⟩), (⟨1, by omega⟩,⟨2*k+7, by omega⟩)),
   ((⟨k+4, by omega⟩,⟨2*k+8, by omega⟩), (⟨k+3, by omega⟩,⟨0, by omega⟩)))

def HasWitness (n : ℕ) := ∃ W : ℕ, (n-1)^6 < W ∧ 1/(W : ℚ) ∈ areas n

private theorem bigWitness (n k : ℕ) (h : 2*k+9 ≤ n) (i : n ≤ 2*k+10) : HasWitness n := by
  let t := oddTriple n k h
  let P := 2*(2*k+7)^2*(4*k^2+30*k+55)*(4*k^2+30*k+57)
  have pos : 0 < P := by dsimp [P]; positivity
  have D : delta (through t.1) (through t.2.1) (through t.2.2) = 1 := by
    simp only [t,oddTriple,delta,cross,through]; push_cast; ring
  have pd : prodD (through t.1) (through t.2.1) (through t.2.2) = (P : ℤ) := by
    simp only [t,oddTriple,prodD,cross,through,P]; push_cast; ring
  have mem := witnessOf t (P:ℤ) (by exact_mod_cast pos) (by rw [D]; decide) (by rw [pd,abs_of_nonneg (by positivity)])
  refine ⟨2*P,?_,by simpa using mem⟩
  calc
    _ ≤ (2*k+9)^6 := by gcongr; omega
    _ < 2*P := by dsimp [P]; ring_nf; omega

theorem witness2 : HasWitness 2 := by
  let t : Triple 2 := (((0,0),(1,1)),((0,1),(1,0)),((0,0),(1,0)))
  have h := witnessOf t 2 (by decide) (by decide) (by decide)
  exact ⟨4,by decide,by norm_num at h ⊢; exact h⟩

theorem witness3 : 1/(30:ℚ) ∈ areas 3 := by
  let t : Triple 3 := (((0,0),(1,2)),((0,2),(2,1)),((0,1),(1,2)))
  have h := witnessOf t 15 (by decide) (by decide) (by decide)
  norm_num at h ⊢; exact h

theorem witness4 : HasWitness 4 := by
  let t : Triple 4 := (((0,0),(3,2)),((0,1),(2,0)),((0,3),(1,0)))
  have h := witnessOf t 385 (by decide) (by decide) (by decide)
  exact ⟨770,by decide,by norm_num at h ⊢; exact h⟩

theorem witness5 : HasWitness 5 := by
  let t : Triple 5 := (((0,1),(4,4)),((3,0),(1,3)),((2,4),(1,0)))
  have h := witnessOf t 2574 (by decide) (by decide) (by decide)
  exact ⟨5148,by decide,by norm_num at h ⊢; exact h⟩

theorem witness6 : HasWitness 6 := by
  let t : Triple 6 := (((0,0),(5,4)),((0,4),(4,1)),((2,5),(3,0)))
  have h := witnessOf t 15283 (by decide) (by decide) (by decide)
  exact ⟨30566,by decide,by norm_num at h ⊢; exact h⟩

theorem witness7 : HasWitness 7 := by
  let t : Triple 7 := (((0,1),(6,6)),((5,0),(1,5)),((3,6),(2,0)))
  have h := witnessOf t 44950 (by decide) (by decide) (by decide)
  exact ⟨89900,by decide,by norm_num at h ⊢; exact h⟩

theorem witness8 : HasWitness 8 := by
  let t : Triple 8 := (((0,2),(6,7)),((0,6),(7,4)),((3,7),(5,0)))
  have h := witnessOf t 109980 (by decide) (by decide) (by decide)
  exact ⟨219960,by decide,by norm_num at h ⊢; exact h⟩

theorem witness (n : ℕ) (hn : 2 ≤ n) (hne : n ≠ 3) : HasWitness n := by
  by_cases h : 9 ≤ n
  · exact bigWitness n ((n-9)/2) (by omega) (by omega)
  · have : n ≤ 8 := by omega
    interval_cases n <;> first | contradiction | assumption | exact witness2 | exact witness4 | exact witness5 | exact witness6 | exact witness7 | exact witness8

end GridAreaProof

namespace GridAreaProof
open OMA.S_oeis_a234566

private theorem productBound {n : ℕ} (hn : 2 ≤ n) (t : Triple n) :
    |prodD (through t.1) (through t.2.1) (through t.2.2)| ≤ 2*((n-1:ℕ):ℤ)^6 := by
  let l := through t.1; let m := through t.2.1; let k := through t.2.2
  have bounds (s : Segment n) : |((through s).a : ℚ)| ≤ ((n-1:ℕ):ℚ) ∧ |((through s).b : ℚ)| ≤ ((n-1:ℕ):ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    exact_mod_cast componentBounds s
  obtain ⟨h1,h2⟩ := bounds t.1; obtain ⟨h3,h4⟩ := bounds t.2.1; obtain ⟨h5,h6⟩ := bounds t.2.2
  have h := sharpBound l.a l.b m.a m.b k.a k.b ((n-1:ℕ):ℚ) h1 h2 h3 h4 h5 h6
  exact_mod_cast h

private theorem integerRecip {n W : ℕ} (hn : 2 ≤ n) (hW : 0 < W)
    (cut : (n-1)^6 < W ∨ (n = 3 ∧ W = 30))
    {v : ℚ} (hv : v ∈ areas n) (hle : v ≤ 1/(W:ℚ)) :
    ∃ a : ℕ, 0 < a ∧ v = 1/(a : ℚ) := by
  obtain ⟨t,h,i,j,eqn,hpos⟩ := hv
  let l := through t.1; let m := through t.2.1; let k := through t.2.2
  let d := delta l m k
  let p := |prodD l m k|
  have nz : prodD l m k ≠ 0 := mul_ne_zero (mul_ne_zero h i) j
  have pp : 0 < p := abs_pos.mpr nz
  have pp' : (0:ℚ) < (p : ℤ) := by exact_mod_cast pp
  have vEq : v = (d:ℚ)^2 / (2*(p:ℚ)) := by rw [eqn,area_formula _ _ _ h i j]; dsimp [d,p]; push_cast; rfl
  have hd : d ≠ 0 := by intro e; rw [vEq,e] at hpos; norm_num at hpos
  have Wpos : (0:ℚ) < (W:ℚ) := by exact_mod_cast hW
  have ineq : d^2*(W : ℤ) ≤ 2*p := by
    rw [vEq,div_le_div_iff₀ (by positivity) Wpos,one_mul] at hle
    exact_mod_cast hle
  have bound : p ≤ 2*((n-1:ℕ):ℤ)^6 := productBound hn t
  have result : ∃ a : ℤ, 0 < a ∧ d^2*a = 2*p := by
    by_cases unit : d=1 ∨ d= -1
    · refine ⟨2*p,by omega,?_⟩; rcases unit with e | e <;> rw [e] <;> ring
    have ds : 4 ≤ d^2 := by
      have : d ≤ -2 ∨ 2 ≤ d := by omega
      rcases this with q|q
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos (by omega : d+2 ≤ 0) (by omega : d-2 ≤ 0)]
      · nlinarith [mul_nonneg (by omega : 0 ≤ d+2) (by omega : 0 ≤ d-2)]
    rcases cut with big | ⟨rfl,rfl⟩
    · have big' : ((n-1:ℕ):ℤ)^6 < (W:ℤ) := by exact_mod_cast big
      nlinarith [mul_nonneg (by omega : 0 ≤ d^2-4) (by positivity : (0:ℤ) ≤ W)]
    · norm_num at bound ineq
      have ds' : d^2 = 4 := by
        by_contra g
        have nd : d ≠ 2 := by intro e; apply g; rw [e]; norm_num
        have md : d ≠ -2 := by intro e; apply g; rw [e]; norm_num
        have : d ≤ -3 ∨ 3 ≤ d := by omega
        rcases this with q|q
        · nlinarith [mul_nonneg_of_nonpos_of_nonpos (by omega : d+3 ≤ 0) (by omega : d-3 ≤ 0)]
        · nlinarith [mul_nonneg (by omega : 0 ≤ d+3) (by omega : 0 ≤ d-3)]
      have alt : p % 2 = 0 ∨ p ≤ 60 := tinyBound t
      refine ⟨p/2,by omega,?_⟩; rw [ds']; omega
  obtain ⟨a,ha,eq⟩ := result
  refine ⟨a.toNat,by omega,?_⟩
  have ha' : (0:ℚ) < (a:ℚ) := by exact_mod_cast ha
  have cast : (a.toNat:ℚ) = (a:ℚ) := by exact_mod_cast Int.toNat_of_nonneg ha.le
  rw [cast,vEq,div_eq_div_iff (by positivity) ha'.ne',one_mul]
  exact_mod_cast eq

theorem solution (n : ℕ) (hn : 2 ≤ n) : ∃ a : ℕ, 0 < a ∧ IsLeast (areas n) (1 / (a : ℚ)) := by
  obtain ⟨W,hW,cut,mem⟩ : ∃ W : ℕ, 0 < W ∧ ((n-1)^6 < W ∨ (n=3 ∧ W=30)) ∧ 1/(W:ℚ) ∈ areas n := by
    by_cases h : n = 3
    · subst n; exact ⟨30,by decide,Or.inr ⟨rfl,rfl⟩,witness3⟩
    · obtain ⟨W,hi,hm⟩ := witness n hn h; exact ⟨W,by omega,Or.inl hi,hm⟩
  obtain ⟨v,hv⟩ := (finiteAreas n).isCompact.exists_isLeast ⟨_,mem⟩
  obtain ⟨a,ha,e⟩ := integerRecip hn hW cut hv.1 (hv.2 mem)
  exact ⟨a,ha,e ▸ hv⟩

end GridAreaProof

theorem OMA.solution : type_of% @OMA.S_oeis_a234566.main := GridAreaProof.solution
