import OMAStatements.S_oeis_a389364

namespace Harshad
open OMA.S_oeis_a389364

private abbrev ds (n : ℕ) := (Nat.digits 10 n).sum

private theorem ds_split (a b : ℕ) (h : a < 10) : ds (a + 10*b) = a + ds b := by
  by_cases h0 : a = 0 ∧ b = 0
  · simp [h0.1, h0.2, ds]
  · rw [ds, Nat.digits_add 10 (by decide) a b h (by omega), List.sum_cons]

private theorem ds_ten (a : ℕ) : ds (a*10) = ds a := by
  simpa [Nat.mul_comm] using ds_split 0 a (by decide)

private structure Node where
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  deriving DecidableEq

private def step (v : Node) (u : ℕ) : Node :=
  let a := u+v.a; let b := 9*u+v.b; let c := 81*u+v.c; let e := 729*u+v.e
  ⟨a/10,b/10,c/10,e/10,v.i+a%10,v.j+b%10,v.k+c%10,v.l+e%10⟩

private def Accept (v : Node) (x : ℕ) : Prop :=
  v.i+ds (x+v.a)=9 ∧ v.j+ds (9*x+v.b)=9 ∧ v.k+ds (81*x+v.c)=9 ∧ v.l+ds (729*x+v.e)=9

private instance (v : Node) (x : ℕ) : Decidable (Accept v x) := by unfold Accept; infer_instance

private theorem ds_trans (m x c : ℕ) : ds (m*x+c) =
    (m*(x%10)+c)%10 + ds (m*(x/10)+(m*(x%10)+c)/10) := by
  convert ds_split ((m*(x%10)+c)%10) (m*(x/10)+(m*(x%10)+c)/10) (Nat.mod_lt _ (by decide)) using 2
  have e := Nat.mod_add_div x 10
  have f := Nat.mod_add_div (m*(x%10)+c) 10
  calc
    m*x+c = m*(x%10+10*(x/10))+c := by rw [e]
    _ = (m*(x%10)+c)+10*(m*(x/10)) := by ring
    _ = _ := by nth_rw 1 [←f]; ring

private theorem step_accept {v : Node} {x : ℕ} (h : Accept v x) : Accept (step v (x%10)) (x/10) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  rw [show x+v.a=1*x+v.a by simp, ds_trans 1] at ha
  rw [ds_trans 9] at hb; rw [ds_trans 81] at hc; rw [ds_trans 729] at hd
  simpa only [Accept, step, one_mul, Nat.add_assoc] using And.intro ha (And.intro hb (And.intro hc hd))

private def nodes : List Node := [
  ⟨0,0,0,0,0,0,0,0⟩,
  ⟨0,0,0,0,5,9,9,9⟩,
  ⟨0,0,0,1,5,9,9,8⟩,
  ⟨0,0,1,9,8,9,8,9⟩,
  ⟨0,0,1,10,5,9,8,8⟩,
  ⟨0,0,2,18,7,9,7,9⟩,
  ⟨0,0,3,29,4,9,6,7⟩,
  ⟨0,0,4,36,5,9,5,9⟩,
  ⟨0,0,8,72,1,9,1,9⟩,
  ⟨0,1,9,81,7,8,9,9⟩,
  ⟨0,1,9,81,8,8,9,9⟩,
  ⟨0,1,9,81,9,8,9,9⟩,
  ⟨0,1,9,82,9,8,9,8⟩,
  ⟨0,1,9,83,6,8,9,7⟩,
  ⟨0,1,10,91,8,8,8,8⟩,
  ⟨0,1,11,102,5,8,7,6⟩,
  ⟨0,1,12,109,6,8,6,8⟩,
  ⟨0,1,16,145,2,8,2,8⟩,
  ⟨0,2,18,164,9,7,9,7⟩,
  ⟨0,2,20,182,7,7,7,7⟩,
  ⟨0,2,21,189,8,7,6,9⟩,
  ⟨0,2,24,218,3,7,3,7⟩,
  ⟨0,3,28,255,8,6,8,6⟩,
  ⟨0,3,29,262,9,6,7,8⟩,
  ⟨0,3,32,291,4,6,4,6⟩,
  ⟨0,4,36,328,9,5,9,5⟩,
  ⟨0,4,40,364,5,5,5,5⟩,
  ⟨0,5,48,437,6,4,6,4⟩,
  ⟨0,6,56,510,7,3,7,3⟩,
  ⟨0,7,64,583,8,2,8,2⟩,
  ⟨0,8,72,656,9,1,9,1⟩]
private def capped (v : Node) : Bool := v.i ≤ 9 && v.j ≤ 9 && v.k ≤ 9 && v.l ≤ 9

private theorem no_four (x : ℕ) : ¬ (ds x=9 ∧ ds (9*x)=9 ∧ ds (81*x)=9 ∧ ds (729*x)=9) := by
  have finite0 : nodes.all (fun v => !decide (Accept v 0)) = true := by decide
  have closed : nodes.all (fun v => (List.range 10).all (fun d => !capped (step v d) || decide (step v d ∈ nodes))) = true := by decide
  suffices h : ∀ n v, v ∈ nodes → ¬ Accept v n by
    simpa [Accept,ds] using h x ⟨0,0,0,0,0,0,0,0⟩ (by decide)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv ha
    by_cases hz : n=0
    · subst n; have := List.all_eq_true.mp finite0 v hv; simpa [ha] using this
    have hs := step_accept ha
    let w := step v (n%10)
    have hw : capped w = true := by
      obtain ⟨h1,h2,h3,h4⟩ := hs
      change w.i + _ = _ at h1; change w.j + _ = _ at h2
      change w.k + _ = _ at h3; change w.l + _ = _ at h4
      simp only [capped, Bool.and_eq_true, decide_eq_true_eq]; omega
    have hrow := List.all_eq_true.mp closed v hv
    have hm := List.all_eq_true.mp hrow (n%10) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    change (!capped w || decide (w ∈ nodes)) = true at hm
    simp [hw] at hm
    exact ih (n/10) (Nat.div_lt_self (by omega) (by decide)) w hm hs
private inductive Safe (T x : ℕ) : Prop where
  | top (h : 2500*T ≤ x)
  | mid (h : 500*T ≤ x) (r : x%9 ≠ 1)
  | base (h : 140*T ≤ x) (r : 3 ∣ x)
  | one (h : 126*T ≤ x) (r : 3 ∣ x) (d : ds x=9)
  | two (h : 113*T ≤ x) (r : 3 ∣ x) (u : ℕ) (e : x=9*u) (a : ds u=9) (b : ds x=9)
  | three (h : 101*T ≤ x) (r : 3 ∣ x) (u : ℕ) (e : x=81*u) (a : ds u=9) (b : ds (9*u)=9) (c : ds x=9)

private theorem safe_bound {x T} (h : Safe T x) : 100*T ≤ x := by cases h <;> omega

private theorem scale {x T s a b c : ℕ} (hx : a*T ≤ x) (hs : b ≤ s) (hc : c*10 ≤ a*b) : c*(T*10) ≤ x*s := by
  calc c*(T*10) = (c*10)*T := by ring
       _ ≤ (a*b)*T := Nat.mul_le_mul_right _ hc
       _ = (a*T)*b := by ring
       _ ≤ _ := Nat.mul_le_mul hx hs

private theorem mod_rules (u v : Fin 9) : (u.val*v.val)%9 = v.val →
    (u.val ≠ 1 → 3 ∣ v.val) ∧ (3 ∣ u.val → v.val=0) := by
  have H : ∀ a b : Fin 9, (a.val*b.val)%9 = b.val →
    (a.val ≠ 1 → 3 ∣ b.val) ∧ (3 ∣ a.val → b.val=0) := by decide
  exact H u v

private theorem safe_step {T x s} (h : Safe T x) (hs : 1 < s) (ht : s ≠ 10) (hsum : ds (x*s)=s) : Safe (T*10) (x*s) := by
  have eq := Nat.modEq_digits_sum 9 10 (by decide) (x*s)
  change (x*s)%9 = (ds (x*s))%9 at eq
  rw [hsum] at eq
  have er := eq
  rw [Nat.mul_mod] at er
  have mr := mod_rules ⟨x%9, Nat.mod_lt _ (by decide)⟩ ⟨s%9,Nat.mod_lt _ (by decide)⟩ er
  change (x%9≠1 → 3 ∣ s%9) ∧ (3 ∣ x%9 → s%9=0) at mr
  have next {u : ℕ} (hz : 3 ∣ u) : 3 ∣ u*s := dvd_mul_of_dvd_left hz _
  have large (q : 3 ∣ x) (hn : s ≠ 9) : 18 ≤ s := by
    have := mr.2 (by omega : 3 ∣ x%9); omega
  cases h with
  | top h =>
    by_cases hr : (x*s)%9=1
    · exact .top (scale h (show 19 ≤ s by omega) (by decide))
    · exact .mid (scale h (show 2 ≤ s by omega) (by decide)) hr
  | mid h hr =>
    have hv := mr.1 hr
    exact .base (scale h (show 3 ≤ s by omega) (by decide)) (dvd_mul_of_dvd_right (by omega : 3 ∣ s) _)
  | base h r =>
    by_cases e : s=9
    · subst s; exact .one (scale h (le_refl 9) (by decide)) (next r) hsum
    · exact .base (scale h (large r e) (by decide)) (next r)
  | one h r a =>
    by_cases e : s=9
    · subst s; exact .two (scale h (le_refl 9) (by decide)) (next r) x (by ring) a hsum
    · exact .base (scale h (large r e) (by decide)) (next r)
  | two h r u ht' a b =>
    by_cases e : s=9
    · subst s; exact .three (scale h (le_refl 9) (by decide)) (next r) u (by rw [ht']; ring) a (ht' ▸ b) hsum
    · exact .base (scale h (large r e) (by decide)) (next r)
  | three h r u ht' a b c =>
    by_cases e : s=9
    · subst s
      exact False.elim (no_four u ⟨a,b,ht' ▸ c,by convert hsum using 2; rw [ht']; ring⟩)
    · exact .base (scale h (large r e) (by decide)) (next r)
private inductive Clean : ℕ → ℕ → Prop where
  | root (r : ℕ) (h : r ∈ [19,28,37,46,55,64,73,82,91]) : Clean 0 r
  | grow {k x} (h : Clean k x) (s : ℕ) (hs : 1<s) (ht : s≠10) (d : ds (x*s)=s) : Clean (k+1) (x*s)

private theorem root_sum {r : ℕ} (h : r ∈ [19,28,37,46,55,64,73,82,91]) : ds r=10 := by
  simp at h; rcases h with h|h|h|h|h|h|h|h|h <;> subst r <;> decide

private theorem clean_chain {k x} (h : Clean k x) : Chain k x := by
  induction h with
  | root r hr => exact .root r hr
  | grow _ s hs _ hd ih => exact .grow ih s hs hd

private theorem ds_shift (x e : ℕ) : ds (x*10^e) = ds x := by
  induction e with
  | zero => simp
  | succ e ih => simpa [pow_succ,←Nat.mul_assoc,ds_ten] using ih

private theorem chain_shift {k x} (h : Chain k x) (e : ℕ) : Chain (k+e) (x*10^e) := by
  induction h with
  | root r hr =>
    induction e with
    | zero => simpa using Chain.root r hr
    | succ e ih =>
      simpa [pow_succ,←Nat.mul_assoc] using Chain.grow ih 10 (by decide) (by rw [show (Nat.digits 10 (r*10^e*10)).sum = ds (r*10^e*10) by rfl,ds_ten,ds_shift,root_sum hr])
  | @grow k x _ s hs hsum ih =>
    have h : ds (x*10^e*s) = s := by rw [show x*10^e*s=x*s*10^e by ring,ds_shift];exact hsum
    convert Chain.grow ih s hs h using 1 <;> ring

private theorem clean_factor {k x} (h : Chain k x) : ∃ j u e : ℕ, Clean j u ∧ x=u*10^e ∧ k=j+e := by
  induction h with
  | root r hr => exact ⟨0,r,0,.root r hr,by simp,rfl⟩
  | @grow k x _ s hs hsum ih =>
    obtain ⟨j,u,e,h,rfl,rfl⟩ := ih
    by_cases eq : s=10
    · subst s; exact ⟨j,u,e+1,h,by ring,by omega⟩
    · have d : ds (u*s)=s := by
        change ds (u*10^e*s)=s at hsum
        rwa [show u*10^e*s=u*s*10^e by ring,ds_shift] at hsum
      exact ⟨j+1,u*s,e,.grow h s hs eq d,by ring,by omega⟩
private def lowSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1,x => x%10 + lowSum d (x/10)

private theorem low_sum_eq {x k : ℕ} (hx : x < 10^k) : lowSum k x = ds x := by
  induction k generalizing x with
  | zero =>
    have : x=0 := by simpa using hx
    subst x; rfl
  | succ k ih =>
    have he : x/10 < 10^k := by rw [Nat.div_lt_iff_lt_mul (by decide)];simpa [pow_succ] using hx
    rw [lowSum,ih he,←ds_split _ _ (Nat.mod_lt x (by decide)), Nat.mod_add_div]

private def capAt (y T : ℕ) : ℕ := (if y%9=1 then 2500 else if 3 ∣ y then 140 else 500)*T

private theorem cap_bound (y T : ℕ) : capAt y T ≤ 2500*T := by unfold capAt; split <;> (first | rfl | split <;> omega)
private theorem cap_safe {y T : ℕ} (h : capAt y T ≤ y) : Safe T y := by
  unfold capAt at h
  split at h
  · exact .top h
  · rename_i hr; split at h
    · exact .base h (by assumption)
    · exact .mid h hr

private def live : ℕ → List ℕ
  | 0 => [19,28,37,46,55,64,73,82,91]
  | k+1 => (live k).flatMap fun x => ((List.range (9*(k+5)+1)).filter fun s =>
      1<s && s != 10 && x*s < capAt (x*s) (10^(k+1)) && lowSum (k+5) (x*s)==s).map (x*·)

private theorem live_cover {k x} (h : Clean k x) : x ∈ live k ∨ Safe (10^k) x := by
  induction h with
  | root r hr => exact Or.inl hr
  | @grow k x _ s hs ht d ih =>
    rcases ih with hx|hx
    · by_cases hcap : x*s < capAt (x*s) (10^(k+1))
      · left
        have hnum : x*s < 10^(k+5) := calc
          x*s < capAt (x*s) (10^(k+1)) := hcap
          _ ≤ 2500*(10^(k+1)) := cap_bound _ _
          _ ≤ 10^(k+5) := by simp only [Nat.pow_succ]; omega
        have hlen := (Nat.digits_length_le_iff (k:=k+5) (by decide : 1<10) (x*s)).mpr hnum
        have hsum := List.sum_le_card_nsmul (Nat.digits 10 (x*s)) 9 fun i hi =>
          show i ≤ 9 by have := Nat.digits_lt_base (by decide : 1<10) hi; omega
        change (Nat.digits 10 (x*s)).sum ≤ _ at hsum
        rw [show (Nat.digits 10 (x*s)).sum = s from d, nsmul_eq_mul] at hsum
        change s ≤ (Nat.digits 10 (x*s)).length * 9 at hsum
        have hslt : s < 9*(k+5)+1 := by omega
        rw [live,List.mem_flatMap]; refine ⟨x,hx,List.mem_map.mpr ⟨s,?_,rfl⟩⟩
        simp [List.mem_filter,hs,ht,hcap,low_sum_eq hnum,d,hslt]
      · exact Or.inr (cap_safe (by omega))
    · simpa [pow_succ] using Or.inr (a:= x*s∈live (k+1)) (safe_step hx hs ht d)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem live_stop : live 7 = [] := by decide +kernel

private theorem empty_after {k : ℕ} (hk : 7 ≤ k) : live k = [] := by
  induction k, hk using Nat.le_induction with
  | base => exact live_stop
  | succ k hk ih => simp [live,ih]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem replay : (List.range 7).all (fun k => (live k).all (fun x =>
    decide (9723402 ≤ x → 10^(k+1) ≤ x → x < 10^(k+2) → x = 9723402 ∨ x = 74401740))) = true := by decide +kernel

private theorem clean_large {j u : ℕ} (h : Clean j u) (h1 : 10^(j+1) ≤ u) (h2 : u < 10^(j+2)) (hu : 9723402 ≤ u) : u=9723402 ∨ u=74401740 := by
  rcases live_cover h with hm|hf
  · have hj : j<7 := by by_contra! hn; rw [empty_after hn] at hm; simp at hm
    have := List.all_eq_true.mp (List.all_eq_true.mp replay j (List.mem_range.mpr hj)) u hm
    exact of_decide_eq_true this hu h1 h2
  · have := safe_bound hf; rw [show j+2=j+2 from rfl,pow_add] at h2; omega
private def backward : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x => backward k (x / ds x)

private theorem terminal {k x} (h : Chain k x) : backward k x ∈ [19,28,37,46,55,64,73,82,91] := by
  induction h with
  | root r hr => exact hr
  | grow h s hs hd ih =>
    simpa [backward, show ds (_*s)=s from hd, Nat.mul_div_cancel _ (by omega : 0<s)] using ih

private theorem primitive_first : Primitive 9723402 := by
  constructor
  · refine ⟨5,by decide,?_,by decide,by decide⟩
    exact Chain.grow (Chain.grow (Chain.grow (Chain.grow (Chain.grow (Chain.root 19 (by decide)) 13 (by decide) (by decide)) 9 (by decide) (by decide)) 9 (by decide) (by decide)) 18 (by decide) (by decide)) 27 (by decide) (by decide)
  · rintro ⟨m,hm,e⟩; omega

private theorem primitive_last : Primitive 74401740 := by
  constructor
  · refine ⟨6,by decide,?_,by decide,by decide⟩
    exact Chain.grow (Chain.grow (Chain.grow (Chain.grow (Chain.grow (Chain.grow (Chain.root 28 (by decide)) 5 (by decide) (by decide)) 9 (by decide) (by decide)) 9 (by decide) (by decide)) 9 (by decide) (by decide)) 27 (by decide) (by decide)) 27 (by decide) (by decide)
  · rintro ⟨m,⟨k,hk,h,h1,h2⟩,e⟩
    have : m=7440174 := by omega
    subst m
    have small (hs : k≤4) : False := by
      have hh : 10^(k+2) ≤ (10:ℕ)^6 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have big (hs : 6≤k) : False := by
      have hh : (10:ℕ)^7 ≤ 10^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have : k=5 := by by_contra! hh; rcases lt_or_gt_of_ne hh with lo|hi; exact small (by omega); exact big (by omega)
    subst k
    exact (by decide : backward 5 7440174 ∉ [19,28,37,46,55,64,73,82,91]) (terminal h)

private theorem last_two {n} (hp : Primitive n) (hn : 9723402 ≤ n) : n=9723402 ∨ n=74401740 := by
  obtain ⟨⟨k,hk,h,h1,h2⟩,prim⟩ := hp
  obtain ⟨j,u,e,hc,rfl,rfl⟩ := clean_factor h
  cases e with
  | zero => simp only [pow_zero,mul_one,Nat.add_zero] at *; exact clean_large hc h1 h2 hn
  | succ f =>
    have pos : 0<j+f := by
      by_contra! hh
      have hj : j=0 := by omega
      have hf : f=0 := by omega
      subst j; subst f; norm_num at h2 hn; omega
    have ht (a : ℕ) : (10:ℕ)^(j+(f+1)+a)=10^(j+f+a)*10 := by rw [show j+(f+1)+a=(j+f+a)+1 by omega,pow_succ]
    rw [ht 1, show u*10^(f+1)=(u*10^f)*10 by ring] at h1
    rw [ht 2, show u*10^(f+1)=(u*10^f)*10 by ring] at h2
    exact False.elim (prim ⟨u*10^f,⟨j+f,pos,chain_shift (clean_chain hc) f,by omega,by omega⟩,by ring⟩)

end Harshad

theorem OMA.solution : type_of% @OMA.S_oeis_a389364.main := by
  exact ⟨Harshad.primitive_first,Harshad.primitive_last,fun _ hp hn => Harshad.last_two hp hn⟩
