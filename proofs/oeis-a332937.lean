import OMAStatements.S_oeis_a332937

namespace Rotation
open Finset Filter Topology
noncomputable section

private def avg (f : ℕ → ℝ) (N : ℕ) := (∑ n ∈ range N, f n)/N
private def saw (a b : ℝ) (n : ℕ) := Int.fract (n*a+b)
def freq (a b u : ℝ) (N : ℕ) :=
  avg (fun n ↦ if saw a b n < u then 1 else 0) N

private def shifts (a : ℝ) : AddSubgroup ℝ where
  carrier := {s | ∀ b, Tendsto (fun N ↦ avg (saw a (b+s)) N - avg (saw a b) N) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy b
    simpa [add_assoc] using (hy (b+x)).add (hx b)
  neg_mem' := by
    intro x hx b
    simpa using (hx (b+-x)).neg

private theorem mem_shifts (a : ℝ) : a ∈ shifts a := by
  intro b
  have he (N : ℕ) : avg (saw a (b+a)) N - avg (saw a b) N =
      (saw a b N - saw a b 0)/N := by
    simp only [avg,← sub_div,← sum_sub_distrib]
    have h (n : ℕ) : saw a (b+a) n = saw a b (n+1) := by
      unfold saw
      push_cast
      ring_nf
    simp_rw [h]
    rw [sum_range_sub]
  simp_rw [he]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_div_atTop_nhds_zero_nat (-1:ℝ)) (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  · intro n
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold saw
    norm_num
    linarith [Int.fract_nonneg ((n:ℝ)*a+b),Int.fract_lt_one b]
  · intro n
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold saw
    norm_num
    linarith [Int.fract_lt_one ((n:ℝ)*a+b),Int.fract_nonneg b]

private theorem dense_shifts {a : ℝ} (ha : Irrational a) : Dense (shifts a : Set ℝ) := by
  apply Dense.mono (s₁ := (AddSubgroup.closure {a,1} : Set ℝ)) ?_
    (dense_addSubgroupClosure_pair_iff.2 (by simpa using ha))
  apply (AddSubgroup.closure_le _).2
  apply Set.pair_subset_iff.2
  refine ⟨mem_shifts _,?_⟩
  intro b
  have he : saw a (b+1) = saw a b := by funext n; simp [saw,← add_assoc]
  change Tendsto (fun N ↦ avg (saw a (b+1)) N - avg (saw a b) N) atTop (𝓝 0)
  simp [he]

private theorem identity (x u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (if Int.fract x < u then (1:ℝ) else 0) = Int.fract (x-u) - Int.fract x + u := by
  have hx := Int.fract_nonneg x
  have hx' := Int.fract_lt_one x
  have he := Int.floor_add_fract x
  split_ifs with h
  · have hs : Int.fract (x-u) = Int.fract x-u+1 := by
      apply Int.fract_eq_iff.2
      refine ⟨by linarith,by linarith,⌊x⌋-1,?_⟩
      push_cast; linarith
    linarith
  · have hs : Int.fract (x-u) = Int.fract x-u := by
      exact Int.fract_eq_iff.2 ⟨by linarith,by linarith,⌊x⌋,by linarith⟩
    linarith

private theorem freq_shift {a u : ℝ} (hu : u ∈ shifts a) (h0 : 0 ≤ u) (h1 : u ≤ 1) (b : ℝ) :
    Tendsto (freq a b u) atTop (𝓝 u) := by
  have h := ((shifts a).neg_mem hu : -u ∈ shifts a)
  have ht := (show Tendsto (fun N ↦ avg (saw a (b+-u)) N - avg (saw a b) N) atTop (𝓝 0) from h b).add_const u
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have he (n : ℕ) : (if saw a b n < u then (1:ℝ) else 0) =
      saw a (b+-u) n - saw a b n + u := by
    have h := identity ((n:ℝ)*a+b) u h0 h1
    by_cases hh : saw a b n < u
    · have hh' : Int.fract ((n:ℝ)*a+b) < u := hh
      rw [if_pos hh, show saw a (b+-u) n = Int.fract (n*a+b-u) by simp [saw,sub_eq_add_neg,add_assoc]]
      simpa [hh',saw] using h
    · have hh' : ¬Int.fract ((n:ℝ)*a+b) < u := hh
      rw [if_neg hh, show saw a (b+-u) n = Int.fract (n*a+b-u) by simp [saw,sub_eq_add_neg,add_assoc]]
      simpa [hh',saw] using h
  simp only [freq,avg,he,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  field_simp

private theorem mono_freq {a b u v : ℝ} (huv : u ≤ v) (N : ℕ) : freq a b u N ≤ freq a b v N := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact sum_le_sum fun n _ ↦ by split_ifs <;> linarith

theorem freq_limit {a : ℝ} (ha : Irrational a) (b : ℝ) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    Tendsto (freq a b u) atTop (𝓝 u) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨v,hv,hlo,hhi⟩ := (dense_shifts ha).exists_between (max_lt hl h0)
    have ht := (freq_shift hv (le_of_lt ((le_max_right ..).trans_lt hlo)) (hhi.trans h1).le b)
      |>.eventually_const_lt ((le_max_left ..).trans_lt hlo)
    filter_upwards [ht] with N hN using hN.trans_le (mono_freq hhi.le N)
  · intro l hl
    obtain ⟨v,hv,hlo,hhi⟩ := (dense_shifts ha).exists_between (lt_min hl h1)
    have ht := (freq_shift hv (h0.trans hlo).le (hhi.le.trans (min_le_right ..)) b)
      |>.eventually_lt_const (hhi.trans_le (min_le_left ..))
    filter_upwards [ht] with N hN using (mono_freq hlo.le N).trans_lt hN

theorem interval_limit {a : ℝ} (ha : Irrational a) (b : ℝ) {l u : ℝ}
    (hl : 0 < l) (hlu : l < u) (hu : u < 1) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ range N,
      if l ≤ Int.fract (n*a+b) ∧ Int.fract (n*a+b) < u then (1:ℝ) else 0)/N)
      atTop (𝓝 (u-l)) := by
  apply ((freq_limit ha b (hl.trans hlu) hu).sub (freq_limit ha b hl (hlu.trans hu))).congr
  intro N
  simp only [freq,avg,← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro n _
  unfold saw
  split_ifs <;> grind

theorem below_limit {a : ℝ} (ha : Irrational a) (b : ℝ) {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) :
    Tendsto (fun N : ℕ ↦ (((range N).filter fun n : ℕ ↦ Int.fract (n*a+b) < u).card:ℝ)/N)
      atTop (𝓝 u) := by
  rcases lt_or_eq_of_le h1 with hu|rfl
  · apply (freq_limit ha b h0 hu).congr
    intro n
    simp only [freq,avg,saw,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    congr 1
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [Int.fract_lt_one,show n ≠ 0 by omega]

end
end Rotation

namespace OMA.S_oeis_a332937

open scoped goldenRatio
noncomputable section


theorem gcd_formula (n : ℕ) : g n = Nat.gcd (n-1) (beatty n) := by
  norm_num [g,wythoff,Nat.fib_add_two]
  rw [show 2*beatty n + (n-1) = beatty n + (beatty n + (n-1)) by omega]
  simp [Nat.gcd_comm]

theorem adjacent (n k : ℕ) : Nat.gcd (wythoff n k) (wythoff n (k+1)) = g n := by
  induction k with
  | zero => simp [wythoff,gcd_formula,Nat.gcd_comm]
  | succ k ih =>
    have h : wythoff n (k+2) = wythoff n k + wythoff n (k+1) := by
      unfold wythoff
      rw [Nat.fib_add_two (n := k+1),Nat.fib_add_two (n := k)]
      ring
    rw [h,Nat.gcd_add_self_right,Nat.gcd_comm,ih]

private theorem phi_bounds : (1618/1000:ℝ) < φ ∧ φ < 1619/1000 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg (5:ℝ)
  unfold Real.goldenRatio
  constructor <;> nlinarith

private theorem bounds (n : ℕ) : (beatty n : ℝ) ≤ n*φ ∧ (n:ℝ)*φ < beatty n+1 :=
  ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le),Nat.lt_floor_add_one _⟩

private theorem even_among_three (n : ℕ) :
    2 ∣ beatty n ∨ 2 ∣ beatty (n+2) ∨ 2 ∣ beatty (n+4) := by
  have h0 := bounds n
  have h2 := bounds (n+2)
  have h4 := bounds (n+4)
  push_cast at h2 h4
  have hstep1 : beatty n + 3 ≤ beatty (n+2) ∧ beatty (n+2) ≤ beatty n+4 := by
    have h1 : (beatty n:ℝ)+2 < beatty (n+2) := by linarith [h0.1,h2.2,phi_bounds.1]
    have h3 : (beatty (n+2):ℝ) < beatty n+5 := by linarith [h0.2,h2.1,phi_bounds.2]
    have hl : beatty n+2 < beatty (n+2) := by exact_mod_cast h1
    have hu : beatty (n+2) < beatty n+5 := by exact_mod_cast h3
    omega
  have h1 : (beatty (n+2):ℝ)+2 < beatty (n+4) := by linarith [h2.1,h4.2,phi_bounds.1]
  have h3 : (beatty (n+4):ℝ) < beatty (n+2)+5 := by linarith [h2.2,h4.1,phi_bounds.2]
  have h7 : (beatty (n+4):ℝ) < beatty n+8 := by linarith [h0.2,h4.1,phi_bounds.2]
  have hh1 : beatty (n+2)+2 < beatty (n+4) := by exact_mod_cast h1
  have hh3 : beatty (n+4) < beatty (n+2)+5 := by exact_mod_cast h3
  have hh7 : beatty (n+4) < beatty n+8 := by exact_mod_cast h7
  omega

private theorem obstruction {n : ℕ} (hn : 2 ∣ n-1) (hb : 2 ∣ beatty n) : g n ≠ 1 := by
  rw [gcd_formula]
  have := Nat.dvd_gcd hn hb
  omega

theorem no_six (n : ℕ) (hn : 0 < n) : ∃ i < 6, g (n+i) ≠ 1 := by
  by_cases h : 2 ∣ n-1
  · rcases even_among_three n with hb | hb | hb
    · exact ⟨0,by decide,obstruction (by omega) (by simpa using hb)⟩
    · exact ⟨2,by decide,obstruction (by omega) hb⟩
    · exact ⟨4,by decide,obstruction (by omega) hb⟩
  · rcases even_among_three (n+1) with hb | hb | hb
    · exact ⟨1,by decide,obstruction (by omega) hb⟩
    · exact ⟨3,by decide,obstruction (by omega) hb⟩
    · exact ⟨5,by decide,obstruction (by omega) hb⟩

theorem five : ∀ i < 5, g (36+i) = 1 := by
  intro i hi
  rw [gcd_formula]
  have aux (n k : ℕ) (hl : (k:ℝ) ≤ n*φ) (hu : (n:ℝ)*φ < k+1) : beatty n = k :=
    (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le)).2 ⟨hl,hu⟩
  interval_cases i <;> norm_num
  all_goals
    first
    | rw [aux 36 58 (by norm_num; linarith [phi_bounds.1]) (by norm_num; linarith [phi_bounds.2])]; decide
    | rw [aux 37 59 (by norm_num; linarith [phi_bounds.1]) (by norm_num; linarith [phi_bounds.2])]; decide
    | rw [aux 38 61 (by norm_num; linarith [phi_bounds.1]) (by norm_num; linarith [phi_bounds.2])]; decide
    | rw [aux 39 63 (by norm_num; linarith [phi_bounds.1]) (by norm_num; linarith [phi_bounds.2])]; decide
    | rw [aux 40 64 (by norm_num; linarith [phi_bounds.1]) (by norm_num; linarith [phi_bounds.2])]; decide

theorem prime_rows (p : ℕ) (hp : p.Prime) (h3 : 3 < p) : g (1+p) = 1 := by
  rw [gcd_formula, show 1+p-1 = p by omega]
  apply hp.coprime_iff_not_dvd.2
  have h5 : 5 ≤ p := by
    by_contra! h
    have : p = 4 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 4) hp
  have h5' : (5:ℝ) ≤ p := by exact_mod_cast h5
  obtain ⟨hl,hu⟩ := bounds (1+p)
  push_cast at hl hu
  have hgt : (p:ℝ) < beatty (1+p) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h5') (sub_nonneg.2 Real.one_lt_goldenRatio.le),phi_bounds.1]
  have hlt : (beatty (1+p):ℝ) < 2*p := by
    nlinarith [mul_nonneg (sub_nonneg.2 h5') (sub_nonneg.2 phi_bounds.2.le),phi_bounds.2]
  have h1 : p < beatty (1+p) := by exact_mod_cast hgt
  have h2 : beatty (1+p) < 2*p := by exact_mod_cast hlt
  rintro ⟨k,hk⟩
  have hkle : k ≤ 1 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    nlinarith
  interval_cases k <;> simp_all

def phase (n : ℕ) : ℝ := n*φ - beatty n

theorem five_parity (n : ℕ) (hn : 0 < n) :
    (∀ i < 5, ¬ 2 ∣ g (n+i)) ↔
      2 ∣ n ∧ 2 ∣ beatty n ∧ 5-3*φ ≤ phase n ∧ phase n < 2-φ := by
  have he (i : ℕ) : 2 ∣ g (n+i) ↔ 2 ∣ n+i-1 ∧ 2 ∣ beatty (n+i) := by
    rw [gcd_formula,Nat.dvd_gcd_iff]
  have h0 := bounds n
  have h1 := bounds (n+1)
  have h3 := bounds (n+3)
  push_cast at h1 h3
  have ha1 : beatty n+1 ≤ beatty (n+1) ∧ beatty (n+1) ≤ beatty n+2 := by
    have hl : (beatty n:ℝ) < beatty (n+1) := by linarith [h0.1,h1.2,phi_bounds.1]
    have hu : (beatty (n+1):ℝ) < beatty n+3 := by linarith [h0.2,h1.1,phi_bounds.2]
    have : beatty n < beatty (n+1) := by exact_mod_cast hl
    have : beatty (n+1) < beatty n+3 := by exact_mod_cast hu
    omega
  have ha3 : beatty n+4 ≤ beatty (n+3) ∧ beatty (n+3) ≤ beatty n+5 := by
    have hl : (beatty n:ℝ)+3 < beatty (n+3) := by linarith [h0.1,h3.2,phi_bounds.1]
    have hu : (beatty (n+3):ℝ) < beatty n+6 := by linarith [h0.2,h3.1,phi_bounds.2]
    have : beatty n+3 < beatty (n+3) := by exact_mod_cast hl
    have : beatty (n+3) < beatty n+6 := by exact_mod_cast hu
    omega
  have hgap : beatty (n+1)+2 < beatty (n+3) := by
    have : (beatty (n+1):ℝ)+2 < beatty (n+3) := by linarith [h1.1,h3.2,phi_bounds.1]
    exact_mod_cast this
  unfold phase
  constructor
  · intro h
    have hne : 2 ∣ n := by
      by_contra hh
      rcases even_among_three n with hb | hb | hb
      · exact h 0 (by decide) ((he 0).2 ⟨by omega,by simpa using hb⟩)
      · exact h 2 (by decide) ((he 2).2 ⟨by omega,hb⟩)
      · exact h 4 (by decide) ((he 4).2 ⟨by omega,hb⟩)
    have ho1 : ¬2 ∣ beatty (n+1) := fun hb ↦ h 1 (by decide) ((he 1).2 ⟨by omega,hb⟩)
    have ho3 : ¬2 ∣ beatty (n+3) := fun hb ↦ h 3 (by decide) ((he 3).2 ⟨by omega,hb⟩)
    have hb1 : beatty (n+1) = beatty n+1 := by omega
    have hb3 : beatty (n+3) = beatty n+5 := by omega
    rw [hb1] at h1; rw [hb3] at h3
    push_cast at h1 h3
    exact ⟨hne,by omega,by linarith [h3.1],by linarith [h1.2]⟩
  · rintro ⟨hne,hbe,hlo,hhi⟩ i hi
    have hb1 : beatty (n+1) < beatty n+2 := by
      have : (beatty (n+1):ℝ) < beatty n+2 := by linarith [h1.1]
      exact_mod_cast this
    have hb3 : beatty n+4 < beatty (n+3) := by
      have : (beatty n:ℝ)+4 < beatty (n+3) := by linarith [h3.2]
      exact_mod_cast this
    rw [he]
    interval_cases i <;> omega

end
end OMA.S_oeis_a332937

namespace OMA.S_oeis_a332937
open scoped goldenRatio
open Finset Filter Topology
noncomputable section

def multiples (N d : ℕ) := (Icc 1 (N/d)).filter fun q ↦ d ∣ beatty (d*q+1)

private theorem norm_bound {q b : ℤ} (hq : 0 < q) :
    1 ≤ |(b:ℝ) -(q:ℝ)*φ| * |(b:ℝ) -(q:ℝ)*ψ| := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hi : (b:ℝ) - q*φ ≠ 0 := by
    intro h
    apply Real.goldenRatio_irrational.ne_rational b q
    apply (eq_div_iff hq').2
    linarith
  have hi' : (b:ℝ) - q*ψ ≠ 0 := by
    intro h
    apply Real.goldenConj_irrational.ne_rational b q
    apply (eq_div_iff hq').2
    linarith
  have he : ((b:ℝ)-q*φ)*(b-q*ψ) = (b^2-b*q-q^2 : ℤ) := by
    push_cast
    nlinarith [congrArg (fun x : ℝ ↦ (b:ℝ)*q*x) Real.goldenRatio_add_goldenConj,
      congrArg (fun x : ℝ ↦ (q:ℝ)^2*x) Real.goldenRatio_mul_goldenConj]
  have hz : b^2-b*q-q^2 ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at he
    exact (mul_ne_zero hi hi') he
  have hab : (1:ℤ) ≤ |b^2-b*q-q^2| := by have := abs_pos.2 hz; omega
  rw [← abs_mul,he]
  exact_mod_cast hab

private theorem separation {q b : ℤ} {d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (herr : |(b:ℝ)-q*φ| * d ≤ 2) : (d:ℝ) ≤ 10*q := by
  have hr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hdd : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hpos := abs_nonneg ((b:ℝ)-q*φ)
  have hb : |(b:ℝ)-q*φ| ≤ 2 := by nlinarith [mul_nonneg hpos (sub_nonneg.2 hdd)]
  have hdiff : 0 < φ-ψ ∧ φ-ψ ≤ 3 := by
    rw [Real.goldenRatio_sub_goldenConj]
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
  have h2 : |(b:ℝ)-q*ψ| ≤ 5*q := calc
    _ = |((b:ℝ)-q*φ)+q*(φ-ψ)| := by ring_nf
    _ ≤ _ := abs_add_le ..
    _ ≤ _ := by rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ (q:ℝ)),abs_of_pos hdiff.1]; nlinarith [mul_le_mul_of_nonneg_left hdiff.2 (by linarith : 0 ≤ (q:ℝ))]
  have hlow := mul_le_mul_of_nonneg_left h2 hpos
  have hnorm := norm_bound (b := b) hq
  nlinarith [mul_le_mul_of_nonneg_right (hnorm.trans hlow) (show 0 ≤ (d:ℝ) by positivity),
    mul_le_mul_of_nonneg_right herr (show 0 ≤ (5:ℝ)*q by positivity)]

private theorem residual {d q : ℕ} (_hd : 0 < d) (h : d ∣ beatty (d*q+1)) :
    ∃ b : ℤ, 0 ≤ ((b:ℝ)-q*φ)*d ∧ ((b:ℝ)-q*φ)*d ≤ 2 := by
  obtain ⟨b,hb⟩ := h
  have h0 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (d*q+1)) Real.goldenRatio_pos.le)
  have h1 := Nat.lt_floor_add_one (((d*q+1:ℕ):ℝ)*φ)
  change (beatty (d*q+1):ℝ) ≤ _ at h0
  change _ < (beatty (d*q+1):ℝ)+1 at h1
  rw [hb] at h0 h1
  push_cast at *
  have hφ : φ < 2 := by nlinarith [Real.goldenRatio_sq,Real.one_lt_goldenRatio]
  exact ⟨b,by push_cast; nlinarith [Real.one_lt_goldenRatio],by push_cast; nlinarith⟩

private theorem separated {d p q : ℕ} (hd : 0 < d) (hpq : p < q)
    (hp : p = 0 ∨ d ∣ beatty (d*p+1)) (hq : d ∣ beatty (d*q+1)) : 10*p+d ≤ 10*q := by
  obtain ⟨b,hb0,hb2⟩ := residual hd hq
  have hex : ∃ c : ℤ, 0 ≤ ((c:ℝ)-p*φ)*d ∧ ((c:ℝ)-p*φ)*d ≤ 2 := by
    rcases hp with rfl|hh
    · exact ⟨0,by simp,by simp⟩
    · exact residual hd hh
  obtain ⟨c,hc0,hc2⟩ := hex
  have he : |((b-c:ℤ):ℝ)-(((q:ℤ)-p:ℤ):ℝ)*φ| * d ≤ 2 := by
    rw [← abs_of_nonneg (a := (d:ℝ)) (by positivity),← abs_mul,abs_le]
    push_cast
    constructor <;> nlinarith
  have h := separation (q := (q:ℤ)-p) (b := b-c) (d := d) (by omega) hd he
  push_cast at h
  exact_mod_cast (show (10:ℝ)*p+d ≤ 10*q by linarith)

theorem multiples_bound (N d : ℕ) (hd : 0 < d) :
    (multiples N d).card * d^2 ≤ 10*N := by
  let box := Icc 1 (10*(N/d)/d)
  have hmap : Set.MapsTo (fun q ↦ 10*q/d) (multiples N d) box := by
    intro q hq
    obtain ⟨hm,hb⟩ := mem_filter.1 hq
    obtain ⟨hpos,hle⟩ := mem_Icc.1 hm
    have hsep := separated hd hpos (Or.inl rfl) hb
    exact mem_Icc.2 ⟨(Nat.le_div_iff_mul_le hd).2 (by omega), Nat.div_le_div_right (by omega)⟩
  have hpair {p q : ℕ} (hp : p ∈ multiples N d) (hq : q ∈ multiples N d) (hl : p < q) :
      10*p/d < 10*q/d := by
    have hh := separated hd hl (Or.inr (mem_filter.1 hp).2) (mem_filter.1 hq).2
    have : (10*p+d)/d ≤ (10*q)/d := Nat.div_le_div_right hh
    rwa [Nat.add_div_right _ hd] at this
  have hi : ((multiples N d : Finset ℕ):Set ℕ).InjOn (fun q ↦ 10*q/d) := by
    intro p hp q hq he
    rcases lt_trichotomy p q with hl|hl|hl
    · exact ((hpair hp hq hl).ne he).elim
    · exact hl
    · exact ((hpair hq hp hl).ne he.symm).elim
  have hc := card_le_card_of_injOn _ hmap hi
  simp [box] at hc
  have h1 := (Nat.le_div_iff_mul_le hd).1 hc
  have h2 := Nat.mul_le_mul_right d h1
  have h3 := Nat.mul_le_mul_left 10 (Nat.div_mul_le_self N d)
  nlinarith

private theorem div_beatty (d q : ℕ) (hd : 0 < d) : d ∣ beatty (d*q+1) ↔
    Int.fract (q*φ+φ/d) < 1/d := by
  let x : ℝ := q*φ+φ/d
  let y : ℝ := ((d*q+1:ℕ):ℝ)*φ
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hp1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hx : 0 ≤ x := by dsimp [x]; have := Real.goldenRatio_pos; positivity
  have hy : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le
  have he : y = x*d := by dsimp [x,y]; push_cast; field_simp
  change d ∣ ⌊y⌋₊ ↔ Int.fract x < 1/d
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨hlo,hhi⟩ := (Nat.floor_eq_iff hy).1 hb
    push_cast at hlo hhi
    rw [he] at hlo hhi
    have hb0 : 0 ≤ x-b := by
      have hbb : (b:ℝ)*d ≤ x*d := by nlinarith only [hlo]
      exact sub_nonneg.2 ((mul_le_mul_iff_left₀ hp).1 hbb)
    have hb1 : x-b < 1/d := (lt_div_iff₀ hp).2 (by nlinarith)
    have hh : Int.fract x = x-b := Int.fract_eq_iff.2
      ⟨hb0,hb1.trans_le ((div_le_one hp).2 hp1),b,by push_cast; ring⟩
    rwa [hh]
  · intro hh
    refine ⟨⌊x⌋₊,(Nat.floor_eq_iff hy).2 ?_⟩
    have hf := Int.floor_add_fract x
    rw [← natCast_floor_eq_intCast_floor hx] at hf
    have hh' := (lt_div_iff₀ hp).1 hh
    push_cast
    rw [he]
    constructor
    · nlinarith [mul_nonneg (Int.fract_nonneg x) hp.le,congrArg (fun z : ℝ ↦ z*d) hf]
    · nlinarith [congrArg (fun z : ℝ ↦ z*d) hf]

private theorem quotient_ratio (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ ↦ ((N/d:ℕ):ℝ)/N) atTop (𝓝 (1/(d:ℝ))) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hlim : Tendsto (fun N : ℕ ↦ 1/(d:ℝ)-1/N) atTop (𝓝 (1/(d:ℝ))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h : (n:ℝ) ≤ (n/d:ℕ)*d+d := by
      exact_mod_cast (show n ≤ n/d*d+d by have h := Nat.div_add_mod n d; rw [Nat.mul_comm d (n/d)] at h; have := Nat.mod_lt n hd; omega)
    rw [le_div_iff₀ hn']; field_simp; nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    apply (div_le_div_iff₀ hn' hp).2
    exact_mod_cast (show n/d*d ≤ 1*n by simp [Nat.div_mul_le_self])

theorem multiples_limit {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N : ℕ ↦ ((multiples N d).card:ℝ)/N) atTop (𝓝 (1/(d:ℝ)^2)) := by
  let b : ℝ := φ+φ/d
  have he (N : ℕ) : (multiples N d).card =
      ((range (N/d)).filter fun n : ℕ ↦ Int.fract (n*φ+b) < 1/d).card := by
    symm
    apply card_bij (fun k _ ↦ k+1)
    · intro k hk
      obtain ⟨h,hf⟩ := mem_filter.1 hk
      have := mem_range.1 h
      apply mem_filter.2
      refine ⟨mem_Icc.2 ⟨by omega,by omega⟩,(div_beatty _ _ hd).2 ?_⟩
      simpa [b,add_mul,add_assoc] using hf
    · intro x _ y _ h; omega
    · intro q hq
      obtain ⟨h,hb⟩ := mem_filter.1 hq
      obtain ⟨hp,hle⟩ := mem_Icc.1 h
      have hr := (div_beatty _ _ hd).1 hb
      refine ⟨q-1,mem_filter.2 ⟨mem_range.2 (by omega),?_⟩,by omega⟩
      have he' : ((q-1:ℕ):ℝ)+1 = q := by exact_mod_cast (show q-1+1 = q by omega)
      have harg : ((q-1:ℕ):ℝ)*φ+b = q*φ+φ/d := by dsimp [b]; nlinarith [congrArg (fun z : ℝ ↦ z*φ) he']
      rwa [harg]
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hlim := (Rotation.below_limit Real.goldenRatio_irrational b (u := 1/(d:ℝ))
    (by positivity) ((div_le_one hp).2 (by exact_mod_cast hd))).comp (Nat.tendsto_div_const_atTop hd.ne')
  have h := hlim.mul (quotient_ratio d hd)
  rw [show 1/(d:ℝ)*(1/d) = 1/d^2 by ring] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop d] with n hn
  have hh : ((n/d:ℕ):ℝ) ≠ 0 := by exact_mod_cast (Nat.div_pos hn hd).ne'
  simp [he,field]

end
end OMA.S_oeis_a332937

namespace OMA.S_oeis_a332937
open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

private def shiftedCount (N : ℕ) := ((Icc 1 N).filter fun m ↦ g (m+1) = 1).card

private theorem gcd_bounds {n : ℕ} (hn : 0 < n) : 0 < g (n+1) ∧ g (n+1) ≤ n := by
  simp only [gcd_formula,Nat.add_sub_cancel]
  exact ⟨Nat.gcd_pos_of_pos_left _ hn,Nat.gcd_le_left _ hn⟩

private theorem count_dvd (d N : ℕ) (hd : 0 < d) :
    (multiples N d).card = ((Icc 1 N).filter fun m ↦ d ∣ g (m+1)).card := by
  apply card_bij (fun q _ ↦ d*q)
  · intro q hq
    obtain ⟨h,hb⟩ := mem_filter.1 hq
    obtain ⟨hp,hle⟩ := mem_Icc.1 h
    simp only [mem_filter,mem_Icc,gcd_formula,Nat.add_sub_cancel,Nat.dvd_gcd_iff]
    exact ⟨⟨Nat.mul_pos hd hp,by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).1 hle⟩,dvd_mul_right ..,hb⟩
  · intro x _ y _ he; exact Nat.eq_of_mul_eq_mul_left hd he
  · intro m hm
    obtain ⟨hr,hg⟩ := mem_filter.1 hm
    obtain ⟨hp,hle⟩ := mem_Icc.1 hr
    simp only [gcd_formula,Nat.add_sub_cancel,Nat.dvd_gcd_iff] at hg
    obtain ⟨q,hq⟩ := hg.1
    subst m
    have hqpos : 1 ≤ q := by cases q with | zero => simp at hp | succ _ => omega
    exact ⟨q,mem_filter.2 ⟨mem_Icc.2 ⟨hqpos, (Nat.le_div_iff_mul_le hd).2 (by simpa [mul_comm] using hle)⟩,hg.2⟩,rfl⟩

private theorem moeb_sum {m N : ℕ} (h0 : 0 < m) (hle : m ≤ N) :
    (∑ d ∈ Icc 1 N, if d ∣ m then (μ d : ℝ) else 0) = if m = 1 then 1 else 0 := by
  have he : (Icc 1 N).filter (· ∣ m) = m.divisors := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h.2,h0.ne'⟩,fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 h0,(Nat.le_of_dvd h0 h.1).trans hle⟩,h.1⟩⟩
  rw [← sum_filter,he]
  have hh := congrArg (fun f : ArithmeticFunction ℤ ↦ f m) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply,one_apply] at hh
  exact_mod_cast hh

private theorem expand (N : ℕ) :
    (shiftedCount N:ℝ) = ∑ d ∈ Icc 1 N, (μ d:ℝ)*(multiples N d).card := by
  simp_rw [shiftedCount,card_filter]
  push_cast
  calc
    _ = ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ g (m+1) then (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro m hm
      obtain ⟨hp,hle⟩ := mem_Icc.1 hm
      rw [moeb_sum (gcd_bounds hp).1 ((gcd_bounds hp).2.trans hle)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro d hd
      rw [count_dvd d N (mem_Icc.1 hd).1,card_filter]
      push_cast
      rw [mul_sum]
      apply sum_congr rfl; intro m _
      split_ifs <;> norm_num

def primitiveConstant : ℝ := ∑' d : ℕ, (μ d:ℝ) * (1/(d:ℝ)^2)

private theorem shifted_limit :
    Tendsto (fun N : ℕ ↦ (shiftedCount N:ℝ)/N) atTop (𝓝 primitiveConstant) := by
  let F (N d : ℕ) : ℝ := (μ d:ℝ)*(((multiples N d).card:ℝ)/N)
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, ‖F N d‖ ≤ 10*(1/(d:ℝ)^2) := by
    filter_upwards [eventually_ge_atTop 1] with N hN d
    rcases d with _|d
    · simp [F,multiples]
    · have hp : 0 < d+1 := by omega
      have hn : (0:ℝ) < N := by exact_mod_cast hN
      have hd : (0:ℝ) < (d+1:ℕ) := by exact_mod_cast hp
      have hh : ((multiples N (d+1)).card:ℝ)*((d+1:ℕ):ℝ)^2 ≤ 10*N := by
        exact_mod_cast multiples_bound N (d+1) hp
      have hmu : |((μ (d+1):ℤ):ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d+1)
      dsimp only [F]
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((multiples N (d+1)).card:ℝ)/N)]
      calc
        _ ≤ 1*(((multiples N (d+1)).card:ℝ)/N) := by gcongr
        _ ≤ _ := by rw [one_mul, mul_one_div,div_le_div_iff₀ hn (sq_pos_of_pos hd)]; exact hh
  have hlim (d : ℕ) : Tendsto (fun N : ℕ ↦ F N d) atTop (𝓝 ((μ d:ℝ)*(1/(d:ℝ)^2))) := by
    rcases d with _|d
    · simp [F,multiples]
    · exact (multiples_limit (Nat.succ_pos _)).const_mul _
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (10:ℝ)
  have h := tendsto_tsum_of_dominated_convergence hs hlim hdom
  apply h.congr
  intro N
  change (∑' d, F N d) = _
  rw [tsum_eq_sum (s := Icc 1 N),expand,sum_div]
  · apply sum_congr rfl; intro _ _; unfold F; ring
  · intro d hd
    by_cases h0 : d = 0
    · simp [h0,F,multiples]
    · have hn : N < d := by simp only [mem_Icc] at hd; omega
      simp [F,multiples,Nat.div_eq_of_lt hn]

private theorem shifted_eq (N : ℕ) :
    primitiveCount (N+1) = shiftedCount N + (if g 1 = 1 then 1 else 0) := by
  simp only [primitiveCount,shiftedCount,card_filter]
  induction N with
  | zero => simp [-sum_boole]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+2),ih]
    conv_rhs => rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    omega

theorem primitive_limit :
    Tendsto (fun N : ℕ ↦ (primitiveCount N:ℝ)/N) atTop (𝓝 primitiveConstant) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hq := (tendsto_natCast_div_add_atTop (1:ℝ))
  have h := (shifted_limit.mul hq).add (tendsto_const_div_atTop_nhds_zero_nat (if g 1 = 1 then (1:ℝ) else 0) |>.comp (tendsto_add_atTop_nat 1))
  simpa only [mul_one,add_zero] using h.congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [shifted_eq]; split_ifs <;> field_simp)

theorem primitiveConstant_eq : primitiveConstant = 6/Real.pi^2 := by
  have hh := LSeries_one_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [LSeries_one_eq_riemannZeta (by norm_num),riemannZeta_two] at hh
  have he : (primitiveConstant:ℂ) = LSeries (fun n ↦ (μ n:ℂ)) 2 := by
    rw [primitiveConstant,Complex.ofReal_tsum]
    unfold LSeries
    apply tsum_congr
    intro n
    rw [LSeries.term_of_ne_zero' (by norm_num : (2:ℂ) ≠ 0)]
    push_cast
    simp [div_eq_mul_inv]
  rw [← he] at hh
  have hr : Real.pi^2/6*primitiveConstant = 1 := by exact_mod_cast hh
  apply (eq_div_iff (by positivity)).2
  linarith

end
end OMA.S_oeis_a332937


namespace OMA.S_oeis_a332937
open scoped goldenRatio
open Filter Topology Finset
noncomputable section

private theorem even_phase (k : ℕ) (hk : 0 < k) :
    (∀ i < 5, ¬2 ∣ g (2*k+i)) ↔ (5-3*φ)/2 ≤ Int.fract (k*φ) ∧ Int.fract (k*φ) < (2-φ)/2 := by
  have hk' : 0 ≤ (k:ℝ)*φ := mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le
  have hfr : Int.fract ((k:ℝ)*φ) = (k:ℝ)*φ-beatty k := by
    rw [Int.fract,beatty,natCast_floor_eq_intCast_floor hk']
  have hk0 := Nat.floor_le hk'
  have hk1 := Nat.lt_floor_add_one ((k:ℝ)*φ)
  change (beatty k:ℝ) ≤ k*φ at hk0
  change (k:ℝ)*φ < beatty k+1 at hk1
  have hz : 0 ≤ (2*k:ℕ)*φ := mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le
  have hz0 := Nat.floor_le hz
  have hz1 := Nat.lt_floor_add_one (((2*k:ℕ):ℝ)*φ)
  change (beatty (2*k):ℝ) ≤ (2*k:ℕ)*φ at hz0
  change ((2*k:ℕ):ℝ)*φ < beatty (2*k)+1 at hz1
  push_cast at hz0 hz1
  have lo : 2*beatty k ≤ beatty (2*k) := by
    have : (2:ℝ)*beatty k < beatty (2*k)+1 := by nlinarith
    have : 2*beatty k < beatty (2*k)+1 := by exact_mod_cast this
    omega
  have hi : beatty (2*k) < 2*beatty k+2 := by
    have : (beatty (2*k):ℝ) < 2*beatty k+2 := by nlinarith
    exact_mod_cast this
  rw [five_parity _ (by omega),hfr]
  unfold phase
  push_cast
  constructor
  · rintro ⟨_,hb,hl,hu⟩
    have h : beatty (2*k) = 2*beatty k := by omega
    rw [h] at hl hu
    push_cast at hl hu
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hl,hu⟩
    have h : beatty (2*k) < 2*beatty k+1 := by
      have : (beatty (2*k):ℝ) < 2*beatty k+1 := by linarith [Real.one_lt_goldenRatio]
      exact_mod_cast this
    have he : beatty (2*k) = 2*beatty k := by omega
    rw [he]
    push_cast
    exact ⟨by omega,by omega,by linarith,by linarith⟩

def FiveOdd (n : ℕ) : Prop := ∀ i < 5, ¬2 ∣ g (n+i)
private instance (n : ℕ) : Decidable (FiveOdd n) := Classical.propDecidable _
def oddFiveCount (N : ℕ) := ((range N).filter fun k ↦ FiveOdd (2*(k+1))).card

theorem odd_five_density :
    Tendsto (fun N : ℕ ↦ (oddFiveCount N:ℝ)/(2*N)) atTop (𝓝 ((2*φ-3)/4)) := by
  classical
  have hφ : 3/2 < φ ∧ φ < 5/3 := by
    have := Real.goldenRatio_sq
    constructor <;> nlinarith [Real.one_lt_goldenRatio]
  have ht := (Rotation.interval_limit Real.goldenRatio_irrational φ
    (l := (5-3*φ)/2) (u := (2-φ)/2) (by linarith [hφ.2]) (by linarith [hφ.1]) (by linarith [hφ.1])).div_const 2
  convert ht using 1
  · funext N
    have he : (oddFiveCount N:ℝ) = ∑ n ∈ range N,
        if (5-3*φ)/2 ≤ Int.fract (n*φ+φ) ∧ Int.fract (n*φ+φ) < (2-φ)/2 then (1:ℝ) else 0 := by
      rw [oddFiveCount,card_filter]
      push_cast
      apply sum_congr rfl
      intro n _
      have h := even_phase (n+1) (Nat.succ_pos _)
      push_cast at h
      rw [add_mul,one_mul] at h
      change FiveOdd (2*(n+1)) ↔ _ at h
      by_cases hs : FiveOdd (2*(n+1))
      · simp [hs,h.mp hs]
      · rw [if_neg hs,if_neg (mt h.mpr hs)]
    rw [he]
    ring
  · congr 1
    ring

def oddStarts (N : ℕ) := ((Icc 1 N).filter FiveOdd).card

private theorem odd_starts_eq (N : ℕ) : oddStarts N = oddFiveCount (N/2) := by
  classical
  symm
  apply card_bij (fun k _ ↦ 2*(k+1))
  · intro k hk
    obtain ⟨hr,hp⟩ := mem_filter.1 hk
    have htt := mem_range.1 hr
    exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega,by omega⟩,hp⟩
  · intro x _ y _ h
    omega
  · intro n hn
    obtain ⟨hr,hp⟩ := mem_filter.1 hn
    obtain ⟨hl,hu⟩ := mem_Icc.1 hr
    have hd := ((five_parity _ hl).1 hp).1
    have he : 2*(n/2-1+1) = n := by omega
    exact ⟨n/2-1,mem_filter.2 ⟨mem_range.2 (by omega),by simpa [he] using hp⟩,he⟩

theorem odd_starts_density :
    Tendsto (fun N : ℕ ↦ (oddStarts N:ℝ)/N) atTop (𝓝 ((2*φ-3)/4)) := by
  have ht := odd_five_density.comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))
  have hr : Tendsto (fun N : ℕ ↦ (2:ℝ)*(N/2:ℕ)/N) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ ↦ 1 - (1:ℝ)/N) (h := fun _ : ℕ ↦ (1:ℝ))
      (by simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))) tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hp : (0:ℝ) < n := by exact_mod_cast hn
      have h : (n:ℝ) ≤ 2*(n/2:ℕ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
      rw [le_div_iff₀ hp]; field_simp; linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n),one_mul]
      exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have h := ht.mul hr
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : ((n/2:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show n/2 ≠ 0 by omega)
  simp [odd_starts_eq,field]


end
end OMA.S_oeis_a332937

theorem OMA.solution : type_of% @OMA.S_oeis_a332937.main :=
  ⟨fun n _ k _ ↦ OMA.S_oeis_a332937.adjacent n k, ⟨36,by decide,OMA.S_oeis_a332937.five⟩,
   OMA.S_oeis_a332937.no_six, ⟨OMA.S_oeis_a332937.primitiveConstant,OMA.S_oeis_a332937.primitive_limit⟩⟩
