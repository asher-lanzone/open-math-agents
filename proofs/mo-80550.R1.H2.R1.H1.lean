import OMAReductions.R_mo_80550_R1_H2_R1

-- Credit: @asher-lanzone

namespace OMA.BoundedCrossing
open Finset

private def block : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h+1, z => block h z * (z+h+1)

private theorem block_prod (h z : ℕ) : block h z = ∏ k ∈ range h, (z+k+1) := by
  induction h with
  | zero => simp [block]
  | succ h ih => rw [block, prod_range_succ, ih]

private theorem bounds (h z : ℕ) :
    (4*(z+1)*(z+h))^h ≤ 4^h * block h z ^ 2 ∧
    4^h * block h z ^ 2 ≤ ((2*z+h+1)^2)^h := by
  let f := fun k : ℕ => z+k+1
  have heq : 4^h * block h z ^ 2 = ∏ k ∈ range h, (4 * f k * f (h-1-k)) := by
    rw [prod_mul_distrib, prod_mul_distrib, prod_range_reflect]
    simp [f, block_prod, pow_two, mul_assoc]
  rw [heq]
  have pair (k : ℕ) (hk : k ∈ range h) :
      4*(z+1)*(z+h) ≤ 4 * f k * f (h-1-k) ∧
      4 * f k * f (h-1-k) ≤ (2*z+h+1)^2 := by
    let j := h-1-k
    have hj : h = k+j+1 := by dsimp [j]; simp at hk; omega
    change _ ≤ 4*(z+k+1)*(z+j+1) ∧ 4*(z+k+1)*(z+j+1) ≤ _
    rw [hj]
    constructor
    · nlinarith only [Nat.zero_le (k*j)]
    · rcases le_total k j with hl|hl
      · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hl
        rw [hd]; nlinarith only [Nat.zero_le (d*d)]
      · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hl
        rw [hd]; nlinarith only [Nat.zero_le (d*d)]
  constructor
  · simpa using prod_le_prod' (fun k hk => (pair k hk).1)
  · simpa using prod_le_prod' (fun k hk => (pair k hk).2)

private theorem necessary (w i v t : ℕ)
    (hlt : block w t ^ v < block v (t+i) ^ w) :
    4*(t+1)*(t+w) < (2*(t+i)+v+1)^2 := by
  by_contra! hp
  have hi := (bounds v (t+i)).2
  have hlo := (bounds w t).1
  have hh : (4^v * block v (t+i)^2)^w ≤ (4^w * block w t^2)^v := calc
    _ ≤ (((2*(t+i)+v+1)^2)^v)^w := Nat.pow_le_pow_left hi w
    _ ≤ ((4*(t+1)*(t+w))^v)^w := Nat.pow_le_pow_left (Nat.pow_le_pow_left hp v) w
    _ = ((4*(t+1)*(t+w))^w)^v := by rw [← pow_mul, ← pow_mul, Nat.mul_comm v w]
    _ ≤ _ := Nat.pow_le_pow_left hlo v
  have hh' : 4^(v*w) * (block v (t+i)^w)^2 ≤ 4^(v*w) * (block w t^v)^2 := by
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm w v, Nat.mul_comm w 2, Nat.mul_comm v 2] using hh
  have := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.mul_le_mul_left_iff (by positivity : 0 < (4:ℕ)^(v*w))).mp hh')
  exact (not_le_of_gt hlt) this

private theorem small_start (i v r t : ℕ) (hir : i < r) (hw : i+v+r ≤ 20)
    (hlt : block (i+v+r) t ^ v < block v (t+i) ^ (i+v+r)) : t < 100 := by
  by_contra! ht
  let w := i+v+r
  have hmid : 2*(t+i)+v+1 ≤ 2*t+w := by dsimp [w]; omega
  have hwsq : w*w ≤ 400 := Nat.mul_le_mul hw hw
  have hp : (2*(t+i)+v+1)^2 ≤ 4*(t+1)*(t+w) := by
    calc
      _ ≤ (2*t+w)^2 := Nat.pow_le_pow_left hmid 2
      _ ≤ _ := by nlinarith only [hwsq, ht, Nat.zero_le w]
  exact (necessary w i v t hlt).not_ge hp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-80550.R1.lean
open Set in
private theorem slope_symmetric_log {A u v : ℝ} (hu : 0<u) (huv : u<v) (hv : v<A) :
    (Real.log (A+u)-Real.log (A-u))/u < (Real.log (A+v)-Real.log (A-v))/v := by
  let F (x:ℝ) := Real.log (A+x)-Real.log (A-x)
  have ha : 0<A := by linarith
  have der (x : ℝ) (hx : x∈Ico 0 A) : HasDerivAt F (2*A/(A^2-x^2)) x := by
    have hx1 : 0<A+x := by linarith [hx.1]
    have hx2 : 0<A-x := by linarith [hx.2]
    have hz : A^2-x^2≠0 := by nlinarith [mul_pos hx1 hx2]
    have h1 := (((hasDerivAt_const x A).add (hasDerivAt_id x)).log hx1.ne').sub
      (((hasDerivAt_const x A).sub (hasDerivAt_id x)).log hx2.ne')
    have hs : 2*A/(A^2-x^2) = (0+1)/(A+x)-(0-1)/(A-x) := by
      field_simp
      ring
    rw [hs]
    exact h1
  have convexF : StrictConvexOn ℝ (Ico 0 A) F := by
    apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ico ..)
    · exact fun x hx => (der x hx).continuousAt.continuousWithinAt
    · intro a ha' b hb' hab
      have h1 := interior_subset ha'
      have h2 := interior_subset hb'
      rw [(der a h1).deriv,(der b h2).deriv]
      apply div_lt_div_of_pos_left (by positivity)
      · nlinarith [mul_pos (by linarith [h2.1] : 0<A+b) (by linarith [h2.2] : 0<A-b)]
      · nlinarith [mul_pos (by linarith [h1.1] : 0<a+b) (sub_pos.mpr hab)]
  have h := convexF.slope_strict_mono_adjacent (x := 0) (y := u) (z := v)
    (show (0:ℝ)∈Ico 0 A from ⟨le_rfl,ha⟩) (show v∈Ico 0 A from ⟨by linarith,hv⟩) hu huv
  simp only [F,add_zero,sub_zero,sub_self] at h
  rw [div_lt_div_iff₀ hu (sub_pos.mpr huv)] at h
  exact (div_lt_div_iff₀ hu (by linarith)).mpr (by linarith)

open Set in
private theorem endpoint_ratio_lt (x : ℝ) (hx : 0<x) {i v w : ℕ} (hv : 0<v) (hvw : v<w)
    (hmid : w≤2*i+v) :
    ((x+i+v)/(x+i))^w < ((x+w)/x)^v := by
  let A := x+(w:ℝ)/2
  have v' : (0:ℝ)<v := by exact_mod_cast hv
  have w' : (v:ℝ)<w := by exact_mod_cast hvw
  have mid : (w:ℝ)≤2*i+v := by exact_mod_cast hmid
  have h := slope_symmetric_log (A:=A) (u:=(v:ℝ)/2) (v:=(w:ℝ)/2) (by linarith) (by linarith) (by dsimp [A]; linarith)
  have ha0 : 0 < A-v/2 := by dsimp [A]; linarith
  have ha1 : 0 < A+v/2 := by dsimp [A]; linarith
  have hxi : 0 < x+i := by positivity
  have hxi' : 0 < x+i+v := by positivity
  have hxw : 0 < x+w := by positivity
  have hvw' : (0:ℝ)<w := by linarith
  rw [show A+(w:ℝ)/2=x+w by dsimp [A]; ring,show A-(w:ℝ)/2=x by dsimp [A]; ring,
    div_lt_div_iff₀ (by linarith : (0:ℝ)<v/2) (by linarith : (0:ℝ)<w/2)] at h
  have ratio : (x+i+v)/(x+i) ≤ (A+v/2)/(A-v/2) := by
    apply (div_le_div_iff₀ hxi ha0).mpr
    dsimp [A]
    nlinarith [mul_nonneg (show (0:ℝ)≤v by linarith) (show (0:ℝ)≤2*i+v-w by linarith)]
  have logR := Real.log_le_log (div_pos hxi' hxi) ratio
  rw [Real.log_div ha1.ne' ha0.ne'] at logR
  apply (Real.log_lt_log_iff (pow_pos (div_pos hxi' hxi) _) (pow_pos (div_pos hxw hx) _)).mp
  rw [Real.log_pow, Real.log_pow,Real.log_div hxw.ne' hx.ne']
  nlinarith [mul_le_mul_of_nonneg_left logR hvw'.le]


private theorem block_pos (h z : ℕ) : 0 < block h z := by
  induction h with
  | zero => simp [block]
  | succ h ih => rw [block]; positivity

private theorem block_step (h z : ℕ) : block h (z+1) * (z+1) = block h z * (z+h+1) := by
  induction h with
  | zero => simp [block]
  | succ h ih =>
    simp only [block]
    calc
      _ = (block h (z+1)*(z+1))*(z+1+h+1) := by ring
      _ = _ := by rw [ih]; ring

private noncomputable def ratio (w v r s : ℕ) : ℝ := (block w s : ℝ)^v / (block v (s+r) : ℝ)^w

private theorem increasing {w v r : ℕ} (hv : 0 < v) (hvw : v < w) (hmid : w ≤ 2*r+v) :
    StrictMono (ratio w v r) := by
  have hp (a b : ℕ) : 0 < (block a b : ℝ) := by exact_mod_cast block_pos a b
  have step (a b : ℕ) : (block a (b+1):ℝ) / block a b = ((b:ℝ)+1+a)/(b+1) := by
    apply (div_eq_div_iff (hp a b).ne' (by positivity)).mpr
    exact_mod_cast (by simpa only [Nat.add_right_comm b 1 a, mul_comm] using block_step a b)
  apply strictMono_nat_of_lt_succ
  intro s
  have h := endpoint_ratio_lt ((s:ℝ)+1) (by positivity) hv hvw hmid
  have h1 : (((s:ℝ)+1+r+v)/((s:ℝ)+1+r)) = (block v (s+r+1):ℝ)/block v (s+r) := by
    rw [step]; push_cast; ring_nf
  rw [h1, ← step w s, div_pow, div_pow,
    div_lt_div_iff₀ (pow_pos (hp v (s+r)) _) (pow_pos (hp w s) _)] at h
  unfold ratio
  rw [div_lt_div_iff₀ (pow_pos (hp v (s+r)) _) (pow_pos (hp v (s+1+r)) _)]
  simpa only [mul_comm, Nat.add_right_comm s 1 r] using h

private def every : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => every n f && f n

private theorem of_every {f : ℕ → Bool} {n : ℕ} (h : every n f = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hp,hl⟩ := Bool.and_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk|rfl
    · exact ih hp k hk
    · exact hl

private def cmpL (w v r A s : ℕ) := A * block v (s+r)^w
private def cmpR (w v B s : ℕ) := block w s^v * B

private def seek (test : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | n+1, lo =>
    let mid := lo+2^n
    seek test n (if test mid then lo else mid)

private def verified (w i v t : ℕ) : Bool :=
  let r := w-i-v
  let A := block w t ^ v
  let B := block v (t+i) ^ w
  if 4*(t+1)*(t+w) < (2*(t+i)+v+1)^2 then
    if A < B then
      let L := cmpL w v r A
      let R := cmpR w v B
      let k := seek (fun s => decide (L s ≤ R s)) 16 0
      decide (R k < L k) && decide (L (k+1) < R (k+1))
    else true
  else true

private def row (w i v : ℕ) : Bool :=
  if 0 < i ∧ 2 ≤ v ∧ 2*i+v < w then every 100 (verified w i v) else true

private def width (w : ℕ) := every w (fun i => every w (row w i))

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4096 in
private theorem width9 : width 9 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4096 in
private theorem width10 : width 10 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4096 in
private theorem width11 : width 11 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4096 in
private theorem width12 : width 12 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4096 in
private theorem width13 : width 13 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4096 in
private theorem width14 : width 14 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4096 in
private theorem width15 : width 15 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4096 in
private theorem width16 : width 16 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4096 in
private theorem width17 : width 17 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4096 in
private theorem width18 : width 18 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4096 in
private theorem width19 : width 19 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4096 in
private theorem width20 : width 20 = true := by decide +kernel

private theorem checked_width (w : ℕ) (h1 : 8 < w) (h2 : w ≤ 20) : width w = true := by
  interval_cases w
  · exact width9
  · exact width10
  · exact width11
  · exact width12
  · exact width13
  · exact width14
  · exact width15
  · exact width16
  · exact width17
  · exact width18
  · exact width19
  · exact width20

private theorem ratio_le {w v r t s : ℕ} {i : ℕ} :
    ratio w v i t ≤ ratio w v r s ↔
    cmpL w v r (block w t^v) s ≤ cmpR w v (block v (t+i)^w) s := by
  unfold ratio cmpL cmpR
  have hp (a b : ℕ) : 0 < (block a b : ℝ) := by exact_mod_cast block_pos a b
  rw [div_le_div_iff₀ (pow_pos (hp _ _) _) (pow_pos (hp _ _) _)]
  norm_cast

private theorem verified_crossing {w i v r t : ℕ} (hr : w-i-v = r)
    (hv : 0 < v) (hvw : v < w) (hm : w ≤ 2*r+v)
    (h : verified w i v t = true) (hlt : block w t ^ v < block v (t+i) ^ w) :
     let L := cmpL w v r (block w t^v)
     let R := cmpR w v (block v (t+i)^w)
    let k := sInf {s : ℕ | L s ≤ R s}
    L k < R k := by
  intro L R k
  let b := seek (fun s => decide (L s ≤ R s)) 16 0
  have hc : R b < L b ∧ L (b+1) < R (b+1) := by
    simpa only [verified, hr, if_pos (necessary w i v t hlt), if_pos hlt, Bool.and_eq_true, decide_eq_true_eq] using h
  let S := {s : ℕ | L s ≤ R s}
  have hb : b+1 ∈ S := hc.2.le
  have hle : k ≤ b+1 := Nat.sInf_le hb
  have hmem : k ∈ S := Nat.sInf_mem ⟨b+1,hb⟩
  have heq : k = b+1 := by
    by_contra! hh
    have hk : k ≤ b := by omega
    have hm' := (increasing hv hvw hm).monotone hk
    have hl := (ratio_le (w := w) (v := v) (i := i) (r := r) (s := k) (t := t)).mpr hmem
    exact hc.1.not_ge (ratio_le.mp (hl.trans hm'))
  rw [heq]; exact hc.2
end OMA.BoundedCrossing

set_option maxHeartbeats 2800000 in
open OMA.BoundedCrossing in
theorem OMA.solution : OMA.R_mo_80550_R1_H2_R1.H1 := by
  intro i v r hi hv hir t
  dsimp only
  simp only [← block_prod]
  intro hmin hmax hlt
  let w := i+v+r
  have hw : width w = true := checked_width w hmin hmax
  have ht := small_start i v r t hir hmax hlt
  have hirow := of_every (n := w) (f := fun i => every w (row w i)) hw i (by dsimp [w]; omega)
  have hrow := of_every (n := w) (f := row w i) hirow v (by dsimp [w]; omega)
  have hshape : 0 < i ∧ 2 ≤ v ∧ 2*i+v < w := ⟨hi,hv,by dsimp [w]; omega⟩
  have rows : every 100 (verified w i v) = true := by simpa only [row, if_pos hshape] using hrow
  exact verified_crossing (w := w) (i := i) (v := v) (t := t) (r := r)
    (by dsimp [w]; omega) (by omega) (by dsimp [w]; omega) (by dsimp [w]; omega)
    (of_every (n := 100) (f := verified w i v) rows t ht) hlt
