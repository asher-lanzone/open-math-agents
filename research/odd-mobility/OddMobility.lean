import Mathlib

open Finset

namespace OddMobility

noncomputable def positions (n p : ℤ) : Finset (ℤ × ℤ) :=
  (((Ico (p-n) p) ×ˢ (Ico (p-n) p))).filter fun x => x.1 < x.2

noncomputable def fiber (n p t : ℤ) : Finset (ℤ × ℤ) :=
  (positions n p).filter fun x => x.1 + x.2 + 1 = t

noncomputable def hits (n p : ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact (positions n p).filter fun x => ∃ e : ℕ, x.1 + x.2 + 1 = 2^e

theorem odd_sum_iff (i j : ℤ) :
    (∃ e : ℕ, (2*i+1) + (2*j+1) = 2^e) ↔ ∃ e : ℕ, i+j+1 = 2^e := by
  constructor
  · rintro ⟨e | e, he⟩
    · norm_num at he
      omega
    · rw [pow_succ] at he
      exact ⟨e, by omega⟩
  · rintro ⟨e, he⟩
    exact ⟨e+1, by rw [pow_succ]; omega⟩

@[simp] theorem mem_positions {n p i j : ℤ} :
    (i,j) ∈ positions n p ↔ p-n ≤ i ∧ i < j ∧ j < p := by
  simp only [positions, mem_filter, mem_product, mem_Ico]
  omega

@[simp] theorem mem_fiber {n p t i j : ℤ} :
    (i,j) ∈ fiber n p t ↔ (p-n ≤ i ∧ i < j ∧ j < p) ∧ i+j+1=t := by
  simp [fiber]

@[simp] theorem mem_hits {n p i j : ℤ} :
    (i,j) ∈ hits n p ↔ (p-n ≤ i ∧ i < j ∧ j < p) ∧ ∃ e : ℕ, i+j+1=2^e := by
  classical
  simp [hits]

theorem fiber_card (n p t : ℤ) :
    (fiber n p t).card = (min p (t-p+n) - (t+1)/2).toNat := by
  rw [← Int.card_Ico]
  apply card_bij (fun (x : ℤ × ℤ) _ => x.2)
  · rintro ⟨i,j⟩ hx
    simp only [mem_fiber] at hx
    simp only [mem_Ico, lt_min_iff]
    omega
  · rintro ⟨i,j⟩ hx ⟨a,b⟩ hy h
    simp only [mem_fiber] at hx hy
    change j=b at h
    congr 1; omega
  · intro j hj
    simp only [mem_Ico, lt_min_iff] at hj
    exact ⟨(t-1-j,j), mem_fiber.mpr (by omega), rfl⟩

def ramp (s t : ℤ) : ℤ := max 0 (s-t)

theorem centered_fiber_card (n p t : ℤ) (hp : p ≤ n) (ht : 0 < t) :
    ((fiber n p t).card : ℤ) = ramp p ((t+1)/2) - ramp (2*p-n) t := by
  rw [fiber_card]
  unfold ramp
  omega

theorem hits_card_sum (n p : ℤ) (H : ℕ) (hH : 2*p ≤ (H : ℤ)) :
    (hits n p).card = ∑ e ∈ range H, (fiber n p (2^e)).card := by
  classical
  let T := (range H).image (fun e : ℕ => (2:ℤ)^e)
  have hmem : ∀ x ∈ hits n p, x.1+x.2+1 ∈ T := by
    rintro ⟨i,j⟩ hx
    obtain ⟨h, e, he⟩ := mem_hits.mp hx
    apply mem_image.mpr
    refine ⟨e, mem_range.mpr ?_, he.symm⟩
    have hb : (e:ℤ) < (2:ℤ)^e := by exact_mod_cast Nat.lt_two_pow_self (n := e)
    omega
  rw [card_eq_sum_card_fiberwise (f := fun x : ℤ × ℤ => x.1+x.2+1) hmem]
  unfold T
  rw [sum_image (by intro a _ b _ hab; exact (pow_right_injective₀ (by norm_num : (0:ℤ) < 2) (by norm_num)) hab)]
  apply sum_congr rfl
  intro e he
  congr 1
  ext ⟨i,j⟩
  simp only [mem_filter, mem_hits, mem_fiber]
  constructor
  · tauto
  · rintro ⟨h,ht⟩
    exact ⟨⟨h,e,ht⟩,ht⟩

def B (s : ℤ) : ℤ := ∑ e ∈ range s.toNat, ramp s (2^e)

theorem B_eq_sum (s : ℤ) (H : ℕ) (h : s ≤ H) :
    B s = ∑ e ∈ range H, ramp s (2^e) := by
  unfold B
  apply sum_subset (range_mono (by omega))
  intro e _ he
  simp only [mem_range, not_lt] at he
  have hpow : (e:ℤ) < (2:ℤ)^e := by exact_mod_cast Nat.lt_two_pow_self (n := e)
  unfold ramp
  omega

theorem centered_score (n p : ℤ) (hp : 1 ≤ p) (hn : p ≤ n) :
    ((hits n p).card : ℤ) = p-1 + B p - B (2*p-n) := by
  let H := (2*p).toNat
  have hH : 2*p ≤ (H:ℤ) := by dsimp [H]; omega
  rw [hits_card_sum n p (H+1) (by push_cast; omega), Nat.cast_sum]
  have hc (e : ℕ) := centered_fiber_card n p (2^e) hn (by positivity)
  simp_rw [hc]
  rw [sum_sub_distrib, B_eq_sum p H (by omega), B_eq_sum (2*p-n) (H+1) (by push_cast; omega)]
  congr 1
  rw [sum_range_succ']
  simp only [pow_succ, pow_zero]
  have half (e : ℕ) : ((2:ℤ)^e*2+1)/2 = 2^e := by omega
  simp_rw [half]
  norm_num [ramp]
  omega

theorem initial_positive_score (n : ℤ) (hn : 1 ≤ n) : ((hits n n).card : ℤ) = n-1 := by
  rw [centered_score n n hn le_rfl]
  ring_nf

theorem pow_double_le {a b : ℕ} (h : a < b) : (2:ℤ)^a * 2 ≤ 2^b := by
  rw [← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) h

theorem positive_score_le (n p : ℤ) (hp : n ≤ p) :
    (hits n p).card ≤ (n-1).toNat := by
  have heq : (n-1).toNat = (Ioo (p-n) p).card := by rw [Int.card_Ioo]; congr 1; omega
  rw [heq]
  apply card_le_card_of_injOn (f := fun x : ℤ × ℤ => x.2)
  · rintro ⟨i,j⟩ hx
    obtain ⟨h,_⟩ := mem_hits.mp hx
    simp only [mem_coe, mem_Ioo]
    omega
  · rintro ⟨i,j⟩ hx ⟨a,b⟩ hy h
    obtain ⟨hi,e,he⟩ := mem_hits.mp hx
    obtain ⟨ha,f,hf⟩ := mem_hits.mp hy
    change j=b at h
    subst b
    rcases lt_trichotomy e f with hl | rfl | hr
    · have := pow_double_le hl
      omega
    · congr 1; omega
    · have := pow_double_le hr
      omega

theorem nonpositive_score (n p : ℤ) (hp : p ≤ 0) : (hits n p).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨i,j⟩ hx
  obtain ⟨h,e,he⟩ := mem_hits.mp hx
  have : 0 < (2:ℤ)^e := by positivity
  omega

theorem centered_dominates (n p : ℤ) (hn : 1 ≤ n) :
    ∃ q : ℤ, 1 ≤ q ∧ q ≤ n ∧ (hits n p).card ≤ (hits n q).card := by
  by_cases hl : p < 1
  · exact ⟨n,hn,le_rfl,by rw [nonpositive_score n p (by omega)]; omega⟩
  by_cases hr : n < p
  · refine ⟨n,hn,le_rfl,?_⟩
    have h := positive_score_le n p (by omega)
    have := initial_positive_score n hn
    omega
  exact ⟨p,by omega,by omega,le_rfl⟩

private theorem raw_sum (s : ℤ) (k : ℕ) :
    ∑ e ∈ range k, (s - (2:ℤ)^e) = (k:ℤ)*s - 2^k + 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, pow_succ, Nat.cast_succ]; ring

theorem B_lower (s : ℤ) (k : ℕ) : (k:ℤ)*s - 2^k + 1 ≤ B s := by
  let H := max k s.toNat
  have hk : k ≤ H := le_max_left _ _
  have hs : s.toNat ≤ H := le_max_right _ _
  rw [← raw_sum, B_eq_sum s H (by omega)]
  calc
    _ ≤ ∑ e ∈ range k, ramp s (2^e) := sum_le_sum fun _ _ => le_max_right _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => le_max_left _ _

theorem B_affine (s : ℤ) (k : ℕ) (hl : ∀ e < k, (2:ℤ)^e ≤ s) (hu : s ≤ 2^k) :
    B s = (k:ℤ)*s - 2^k + 1 := by
  let H := max k s.toNat
  have hk : k ≤ H := le_max_left _ _
  have hs : s.toNat ≤ H := le_max_right _ _
  rw [← raw_sum, B_eq_sum s H (by omega)]
  calc
    _ = ∑ e ∈ range k, ramp s (2^e) := by
      symm
      apply sum_subset (range_mono hk)
      intro e _ he
      simp only [mem_range, not_lt] at he
      have : (2:ℤ)^k ≤ 2^e := pow_le_pow_right₀ (by norm_num) he
      unfold ramp
      omega
    _ = _ := sum_congr rfl fun e he => max_eq_right (sub_nonneg.mpr (hl e (mem_range.mp he)))

theorem B_mono : Monotone B := by
  intro a b h
  rw [B_eq_sum a b.toNat (by omega), B_eq_sum b b.toNat (by omega)]
  apply sum_le_sum
  intro e _
  unfold ramp
  omega

theorem B_nonpositive (s : ℤ) (hs : s ≤ 0) : B s = 0 := by
  unfold B
  have h : s.toNat = 0 := by omega
  simp [h]

def sqLength (k : ℕ) : ℤ := 2^(2*k+2)
def sqCenter (k : ℕ) : ℤ := 2^(2*k+1) + 2^k

theorem sqLength_eq (k : ℕ) : sqLength k = (4:ℤ)^(k+1) := by
  unfold sqLength
  rw [show (4:ℤ)=2^2 by norm_num, ← pow_mul, Nat.mul_add]

private theorem centered_peak (k : ℕ) (p : ℤ) (hp : 1 ≤ p) (hn : p ≤ sqLength k) :
    (hits (sqLength k) p).card ≤ (hits (sqLength k) (sqCenter k)).card ∧
    ((hits (sqLength k) p).card = (hits (sqLength k) (sqCenter k)).card → p = sqCenter k) := by
  let m := 2*k+1
  let a := (2:ℤ)^m
  let d := (2:ℤ)^k
  have ha : (0:ℤ) < a := by dsimp [a]; positivity
  have hd : (0:ℤ) < d := by dsimp [d]; positivity
  have hda : d < a := pow_lt_pow_right₀ (by norm_num) (show k < m by dsimp [m]; omega)
  have hn' : sqLength k = 2*a := by unfold sqLength a m; rw [show 2*k+2=2*k+1+1 by omega,pow_succ]; ring
  have hc : sqCenter k = a+d := rfl
  have hpow : (2:ℤ)^(m+1)=2*a := by rw [pow_succ]; dsimp [a]; ring
  have hdpow : (2:ℤ)^(k+1)=2*d := by rw [pow_succ]; dsimp [d]; ring
  have hm : (m:ℤ)=2*(k:ℤ)+1 := by dsimp [m]
  have hg (u : ℤ) (hl : a ≤ u) (hu : u ≤ 2*a) :
      B u = ((m:ℤ)+1)*u-2*a+1 := by
    rw [B_affine u (m+1) (fun e he => le_trans
      (pow_le_pow_right₀ (by norm_num) (show e ≤ m by omega)) hl) (by omega),
      Nat.cast_succ,hpow]
  have hbd : B (2*d) = ((k:ℤ)+1)*(2*d)-2*d+1 := by
    rw [B_affine _ (k+1) (fun e he => le_trans
      (pow_le_pow_right₀ (by norm_num) (show e ≤ k+1 by omega)) hdpow.le) hdpow.ge,
      Nat.cast_succ,hdpow]
  have key (u : ℤ) (hl : a ≤ u) (hu : u ≤ 2*a) :
      ((hits (sqLength k) u).card : ℤ) ≤ (hits (sqLength k) (sqCenter k)).card ∧
      (((hits (sqLength k) u).card : ℤ) = (hits (sqLength k) (sqCenter k)).card → u = sqCenter k) := by
    rw [centered_score _ u (by omega) (by omega), centered_score _ (sqCenter k) (by omega) (by omega),
      hn',hc,show 2*(a+d)-2*a = 2*d by ring,hbd,hg u hl hu,hg (a+d) (by omega) (by omega),hm]
    have h₁ := B_lower (2*u-2*a) (k+1)
    have h₂ := B_lower (2*u-2*a) (k+1+1)
    rw [hdpow,Nat.cast_succ] at h₁
    rw [pow_succ _ (k+1),hdpow,Nat.cast_succ,Nat.cast_succ] at h₂
    constructor
    · nlinarith only [h₁,h₂]
    · intro h
      nlinarith only [h₁,h₂,h]
  by_cases hpa : a ≤ p
  · obtain ⟨h₁,h₂⟩ := key p hpa (by omega)
    exact ⟨by exact_mod_cast h₁,fun h => h₂ (by exact_mod_cast h)⟩
  · obtain ⟨h₁,_⟩ := key a le_rfl (by omega)
    have hlt : ((hits (sqLength k) p).card : ℤ) < (hits (sqLength k) a).card := by
      rw [centered_score _ p hp hn,centered_score _ a (by omega) (by omega),
        B_nonpositive (2*p-sqLength k) (by omega), B_nonpositive (2*a-sqLength k) (by omega)]
      have := B_mono (show p ≤ a by omega)
      omega
    omega

theorem power_square_unique (k : ℕ) (p : ℤ) :
    (hits (sqLength k) p).card ≤ (hits (sqLength k) (sqCenter k)).card ∧
    ((hits (sqLength k) p).card = (hits (sqLength k) (sqCenter k)).card → p = sqCenter k) := by
  have hN : 1 ≤ sqLength k := one_le_pow₀ (by norm_num)
  have hC : sqCenter k < sqLength k := by
    have hh : (2:ℤ)^k < 2^(2*k+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    unfold sqCenter sqLength
    rw [show 2*k+2=2*k+1+1 by omega,pow_succ _ (2*k+1)]
    omega
  obtain ⟨hmax,hunique⟩ := centered_peak k (sqLength k) hN le_rfl
  have hlt : (hits (sqLength k) (sqLength k)).card < (hits (sqLength k) (sqCenter k)).card := by
    apply lt_of_le_of_ne hmax
    intro h
    exact hC.ne' (hunique h)
  by_cases hp : p < 1
  · rw [nonpositive_score _ _ (by omega)]; omega
  by_cases hnp : sqLength k < p
  · have := positive_score_le (sqLength k) p (by omega)
    have := initial_positive_score _ hN
    omega
  exact centered_peak k p (by omega) (by omega)

def candidate (n : ℤ) (h : ℕ) : ℤ := (n + 2^(h/2) + (h%2 : ℕ))/2

private theorem linear_peak (n u : ℤ) (h : ℕ) :
    (h:ℤ)*u - B (2*u-n) ≤ (h:ℤ)*candidate n h - B (2*candidate n h-n) ∧
    ((h:ℤ)*u - B (2*u-n) = (h:ℤ)*candidate n h - B (2*candidate n h-n) →
      u ≤ candidate n h) := by
  let k := h/2
  let R := (2:ℤ)^k
  let c := candidate n h
  let q := 2*c-n
  have hlow := B_lower (2*u-n) k
  have hhigh := B_lower (2*u-n) (k+1)
  change (k:ℤ)*(2*u-n)-R+1 ≤ _ at hlow
  rw [Nat.cast_succ,pow_succ] at hhigh
  change ((k:ℤ)+1)*(2*u-n)-R*2+1 ≤ _ at hhigh
  have hpiece (z : ℤ) (h₁ : R-1 ≤ z) (h₂ : z ≤ R) :
      B z = (k:ℤ)*z-R+1 := by
    apply B_affine _ _ _ h₂
    intro e he
    have hh' : (2:ℤ)^e < R := pow_lt_pow_right₀ (by norm_num) he
    omega
  have hnext (z : ℤ) (h₁ : R ≤ z) (h₂ : z ≤ R+1) :
      B z = ((k:ℤ)+1)*z-R*2+1 := by
    have hR : 0 < R := by dsimp [R]; positivity
    rw [B_affine _ (k+1) (fun e he => le_trans
      (pow_le_pow_right₀ (by norm_num) (show e ≤ k by omega)) h₁) (by rw [pow_succ]; change _ ≤ R*2; omega),
      Nat.cast_succ,pow_succ]
  change (h:ℤ)*u - B (2*u-n) ≤ (h:ℤ)*c - B q ∧
    ((h:ℤ)*u - B (2*u-n) = (h:ℤ)*c - B q → u ≤ c)
  by_cases he : h%2=0
  · have hc : c=(n+R)/2 := by simp [c,candidate,he,k,R]
    have hh' : (h:ℤ)=2*(k:ℤ) := by dsimp [k]; omega
    have hq : R-1 ≤ q ∧ q ≤ R := by dsimp [q]; omega
    rw [hh',hpiece q hq.1 hq.2]
    dsimp only [q]
    constructor
    · linarith only [hlow]
    · intro hu
      linarith only [hhigh,hu,show R-1 ≤ 2*c-n from hq.1]
  · have ho : h%2=1 := by omega
    have hc : c=(n+R+1)/2 := by simp [c,candidate,ho,k,R]
    have hh' : (h:ℤ)=2*(k:ℤ)+1 := by dsimp [k]; omega
    have hq : R ≤ q ∧ q ≤ R+1 := by dsimp [q]; omega
    rw [hh',hnext q hq.1 hq.2]
    dsimp only [q]
    constructor
    · by_cases hx : u < c
      · linarith only [show u+1 ≤ c by omega,hlow,show 2*c-n ≤ R+1 from hq.2]
      · linarith only [show c ≤ u by omega,hhigh]
    · intro hu
      linarith only [hhigh,hu]

theorem two_candidates_centered (n : ℕ) (hn : 2 ≤ n) (p : ℤ) (hp : 1 ≤ p) (hpn : p ≤ n) :
    ∃ h ∈ ({n.log2+1,n.log2+2} : Finset ℕ),
      (hits n p).card ≤ (hits n (candidate n h)).card ∧
      ((hits n p).card = (hits n (candidate n h)).card → p ≤ candidate n h) := by
  let m := n.log2
  have hm : 1 ≤ m := (Nat.le_log2 (by omega)).mpr (by simpa)
  have hml : (2:ℤ)^m ≤ n := by exact_mod_cast Nat.log2_self_le (n := n) (by omega)
  have hmu : (n:ℤ) < (2:ℤ)^(m+1) := by exact_mod_cast Nat.lt_log2_self (n := n)
  let v := max p (((n:ℤ)+1)/2)
  have hv : 1 ≤ v ∧ v ≤ n := by dsimp [v]; omega
  have hpv : p ≤ v := le_max_left _ _
  have hnv : (n:ℤ) ≤ 2*v := by dsimp [v]; omega
  have hdom : (hits n p).card ≤ (hits n v).card := by
    by_cases he : p=v
    · rw [he]
    · have hv' : v=((n:ℤ)+1)/2 := by dsimp [v] at *; omega
      have hz (x : ℤ) (hx : x ≤ 1) : B x=0 := by
        rw [B_affine x 0 (by simp) (by simpa)]; simp
      have h₁ := centered_score _ p hp hpn
      have h₂ := centered_score _ v hv.1 hv.2
      rw [hz (2*p-n) (by omega)] at h₁
      rw [hz (2*v-n) (by omega)] at h₂
      have := B_mono hpv
      omega
  have line (r : ℕ) (hr : r=m ∨ r=m+1) (hline : B v=(r:ℤ)*v-2^r+1) :
      (hits n v).card ≤ (hits n (candidate n (r+1))).card ∧
      ((hits n v).card = (hits n (candidate n (r+1))).card → v ≤ candidate n (r+1)) := by
    let c := candidate n (r+1)
    have hkm : (r+1)/2 ≤ m := by omega
    have hRle : (2:ℤ)^((r+1)/2) ≤ n := le_trans (pow_le_pow_right₀ (by norm_num) hkm) hml
    have hR : 0 < (2:ℤ)^((r+1)/2) := by positivity
    have hbit : ((r+1)%2:ℤ) ≤ 1 := by omega
    have hc : 1 ≤ c ∧ c ≤ n := by dsimp [c,candidate]; omega
    have hopt := linear_peak n v (r+1)
    change _ ≤ (↑(r+1):ℤ)*c-B (2*c-n) ∧ (_=(↑(r+1):ℤ)*c-B (2*c-n) → v ≤ c) at hopt
    push_cast at hopt
    have h₁ := centered_score _ v hv.1 hv.2
    have h₂ := centered_score _ c hc.1 hc.2
    rw [hline] at h₁
    have hb := B_lower c r
    change (hits n v).card ≤ (hits n c).card ∧ _
    constructor
    · exact_mod_cast (show ((hits n v).card:ℤ) ≤ (hits n c).card by linarith only [hopt.1,h₁,h₂,hb])
    · intro he
      apply hopt.2
      have he' : ((hits n v).card:ℤ) = (hits n c).card := by exact_mod_cast he
      linarith only [hopt.1,h₁,h₂,hb,he']
  have choose : ∃ r, (r=m ∨ r=m+1) ∧ B v=(r:ℤ)*v-2^r+1 := by
    by_cases h : v ≤ 2^m
    · refine ⟨m,Or.inl rfl,B_affine _ _ ?_ h⟩
      intro e he
      have := (pow_double_le he).trans hml
      omega
    · refine ⟨m+1,Or.inr rfl,B_affine _ _ ?_ (by omega)⟩
      intro e he
      exact le_trans (pow_le_pow_right₀ (by norm_num) (show e ≤ m by omega)) (by omega)
  obtain ⟨r,hr,hline⟩ := choose
  obtain ⟨hu,ht⟩ := line r hr hline
  refine ⟨r+1,?_,hdom.trans hu,fun he => hpv.trans (ht (by omega))⟩
  rcases hr with rfl | rfl <;> simp [m]

def value (n p : ℤ) : ℤ := p-1 + B p - B (2*p-n)

def pick (n x y : ℤ) : ℤ :=
  if value n x < value n y ∨ (value n x = value n y ∧ x ≤ y) then y else x

def winner (n : ℕ) : ℤ :=
  if n ≤ 1 then n else pick n (candidate n (n.log2+1)) (candidate n (n.log2+2))

private theorem admissible (n : ℕ) (hn : 2 ≤ n) (h : ℕ)
    (hh : h ∈ ({n.log2+1,n.log2+2} : Finset ℕ)) :
    1 ≤ candidate n h ∧ candidate n h ≤ n := by
  simp only [mem_insert,mem_singleton] at hh
  have hm : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa)
  have hk : h/2 ≤ n.log2 := by omega
  have hml : (2:ℤ)^n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le (n := n) (by omega)
  have hRle : (2:ℤ)^(h/2) ≤ n := le_trans (pow_le_pow_right₀ (by norm_num) hk) hml
  have hR : 0 < (2:ℤ)^(h/2) := by positivity
  unfold candidate
  omega

private theorem winner_centered (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ winner n ∧ winner n ≤ n ∧ ∀ p : ℤ, 1 ≤ p → p ≤ n →
      (hits n p).card ≤ (hits n (winner n)).card ∧
      ((hits n p).card = (hits n (winner n)).card → p ≤ winner n) := by
  by_cases hsmall : n ≤ 1
  · simp only [winner,if_pos hsmall]
    refine ⟨by omega,le_rfl,?_⟩
    intro p hp hp'
    have : p=n := by omega
    simp [this]
  have hn' : 2 ≤ n := by omega
  let x := candidate n (n.log2+1)
  let y := candidate n (n.log2+2)
  have hx : 1 ≤ x ∧ x ≤ n := admissible n hn' _ (by simp)
  have hy : 1 ≤ y ∧ y ≤ n := admissible n hn' _ (by simp)
  have hvx : ((hits n x).card:ℤ)=value n x := centered_score _ _ hx.1 hx.2
  have hvy : ((hits n y).card:ℤ)=value n y := centered_score _ _ hy.1 hy.2
  rw [winner,if_neg hsmall]
  change 1 ≤ pick n x y ∧ pick n x y ≤ n ∧ _
  have hxy (p : ℤ) (h₁ : 1 ≤ p) (h₂ : p ≤ n) :
      ((hits n p).card ≤ (hits n x).card ∧ ((hits n p).card=(hits n x).card → p ≤ x)) ∨
      ((hits n p).card ≤ (hits n y).card ∧ ((hits n p).card=(hits n y).card → p ≤ y)) := by
    obtain ⟨h,hh,he⟩ := two_candidates_centered n hn' p h₁ h₂
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact Or.inl he
    · exact Or.inr he
  change 1 ≤ pick n x y ∧ pick n x y ≤ n ∧ ∀ p : ℤ, 1 ≤ p → p ≤ n →
    (hits n p).card ≤ (hits n (pick n x y)).card ∧
    ((hits n p).card=(hits n (pick n x y)).card → p ≤ pick n x y)
  unfold pick
  split
  · refine ⟨hy.1,hy.2,?_⟩
    intro p h₁ h₂
    rcases hxy p h₁ h₂ with h | h <;> omega
  · refine ⟨hx.1,hx.2,?_⟩
    intro p h₁ h₂
    rcases hxy p h₁ h₂ with h | h <;> omega

theorem winner_spec (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ winner n ∧ winner n ≤ n ∧ ∀ p : ℤ,
      (hits n p).card ≤ (hits n (winner n)).card ∧
      ((hits n p).card = (hits n (winner n)).card → min (n:ℤ) (max 0 p) ≤ winner n) := by
  obtain ⟨hlo,hhi,hmain⟩ := winner_centered n hn
  refine ⟨hlo,hhi,?_⟩
  intro p
  obtain ⟨hc,ht⟩ := hmain n (by omega) le_rfl
  by_cases hneg : p ≤ 0
  · rw [nonpositive_score _ _ hneg]; omega
  by_cases hpos : n ≤ p
  · have := positive_score_le n p hpos
    have := initial_positive_score n (by omega)
    omega
  obtain ⟨hc',ht'⟩ := hmain p (by omega) (by omega)
  omega

end OddMobility
