import OMAStatements.S_oeis_a059774

namespace A059774
open OMA.S_oeis_a059774 Finset

private theorem nearest (x : ℝ) (k z : ℤ) (ha : (k:ℝ)-1/2 ≤ x) (hb : x ≤ (k:ℝ)+1/2) :
    (x-k)^2 ≤ (x-z)^2 := by
  rcases lt_trichotomy z k with h|h|h
  · have h' : (z:ℝ)+1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt h
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-z by linarith) (show 0 ≤ 2*x-k-z by linarith)]
  · rw [h]
  · have h' : (k:ℝ)+1 ≤ z := by exact_mod_cast Int.add_one_le_of_lt h
    nlinarith [mul_nonneg (show 0 ≤ (z:ℝ)-k by linarith) (show 0 ≤ (z:ℝ)+k-2*x by linarith)]

private def k (a b : ℚ) (i : ℕ) : ℤ := ⌊((i : ℚ)+1)*(a+b)/2 + 1/2⌋
private def coeffA (n : ℕ) : ℚ := ∑ i ∈ range n, ((i:ℚ)+1)^2
private def coeffB (n : ℕ) (a b : ℚ) : ℚ := ∑ i ∈ range n, ((i:ℚ)+1)*k a b i
private def coeffC (n : ℕ) (a b : ℚ) : ℚ := ∑ i ∈ range n, (k a b i : ℚ)^2

private def cell (n : ℕ) (a b q : ℚ) : Bool :=
  let A := coeffA n
  let B := coeffB n a b
  let C := coeffC n a b
  let u := max a (min b (B/A))
  decide (∀ i ∈ range n, (k a b i : ℚ)-1/2 ≤ ((i:ℚ)+1)*a ∧
    ((i:ℚ)+1)*b ≤ (k a b i : ℚ)+1/2) &&
  decide (q ≤ A*u^2-2*B*u+C ∧ (A*u=B ∨ (u=a ∧ B ≤ A*u) ∨ (u=b ∧ A*u ≤ B)))

private theorem cell_sound {n : ℕ} {a b q : ℚ} (hc : cell n a b q = true)
    {t : ℝ} (ha : (a:ℝ) ≤ t) (hb : t ≤ (b:ℝ)) (z : ℕ → ℤ) :
    (q:ℝ) ≤ sqDist n t z := by
  let A := coeffA n
  let B := coeffB n a b
  let C := coeffC n a b
  let u := max a (min b (B/A))
  simp only [cell, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hk, hq, hu⟩ := hc
  have hq' : (q:ℝ) ≤ (A:ℝ)*(u:ℝ)^2-2*(B:ℝ)*(u:ℝ)+(C:ℝ) := by exact_mod_cast hq
  have hA : 0 ≤ (A:ℝ) := by change 0 ≤ ((coeffA n : ℚ):ℝ); unfold coeffA; positivity
  have hs : 0 ≤ ((A:ℝ)*(u:ℝ)-(B:ℝ))*(t-(u:ℝ)) := by
    rcases hu with he|⟨he,hle⟩|⟨he,hle⟩
    · have he' : (A:ℝ)*(u:ℝ)=(B:ℝ) := by exact_mod_cast he
      rw [he']; simp
    · have he' : (u:ℝ)=(a:ℝ) := by exact_mod_cast he
      have hle' : (B:ℝ) ≤ (A:ℝ)*(u:ℝ) := by exact_mod_cast hle
      exact mul_nonneg (sub_nonneg.mpr hle') (sub_nonneg.mpr (he' ▸ ha))
    · have he' : (u:ℝ)=(b:ℝ) := by exact_mod_cast he
      have hle' : (A:ℝ)*(u:ℝ) ≤ (B:ℝ) := by exact_mod_cast hle
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle') (sub_nonpos.mpr (he' ▸ hb))
  calc
    (q:ℝ) ≤ (A:ℝ)*t^2-2*(B:ℝ)*t+(C:ℝ) := by nlinarith [mul_nonneg hA (sq_nonneg (t-(u:ℝ)))]
    _ = ∑ i ∈ range n, (((i:ℝ)+1)*t-(k a b i:ℝ))^2 := by
      dsimp [A,B,C,coeffA,coeffB,coeffC]
      push_cast
      rw [show 2 * (∑ i ∈ range n, ((i:ℝ)+1)*k a b i) * t =
          (∑ i ∈ range n, ((i:ℝ)+1)*k a b i)*(2*t) by ring]
      rw [sum_mul,sum_mul,←sum_sub_distrib,←sum_add_distrib]
      apply sum_congr rfl; intros; ring
    _ ≤ sqDist n t z := by
      apply sum_le_sum
      intro i hi
      obtain ⟨h1,h2⟩ := hk i hi
      have h1' : (k a b i:ℝ)-1/2 ≤ ((i:ℝ)+1)*(a:ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr h1
      have h2' : ((i:ℝ)+1)*(b:ℝ) ≤ (k a b i:ℝ)+1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr h2
      apply nearest
      · exact h1'.trans (mul_le_mul_of_nonneg_left ha (by positivity))
      · exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans h2'

private def cover (n : ℕ) (q a : ℚ) : List ℚ → Bool
  | [] => cell n a (1/2) q
  | b :: bs => cell n a b q && cover n q b bs

private theorem cover_sound {n : ℕ} {q a : ℚ} {bs : List ℚ} (hc : cover n q a bs = true)
    {t : ℝ} (ha : (a:ℝ) ≤ t) (ht : t ≤ 1/2) (z : ℕ → ℤ) : (q:ℝ) ≤ sqDist n t z := by
  induction bs generalizing a with
  | nil =>
    apply cell_sound hc ha _ z
    norm_num; exact ht
  | cons b bs ih =>
    obtain ⟨h, hs⟩ := Bool.and_eq_true_iff.mp hc
    by_cases hb : t ≤ (b:ℝ)
    · exact cell_sound h ha hb z
    · exact ih hs (le_of_not_ge hb)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem cert2 {t : ℝ} (ha : 1/4 ≤ t) (hb : t ≤ 1/2) (z : ℕ → ℤ) :
    (1/5 : ℝ) ≤ sqDist 2 t z := by
  have h := @cover_sound 2 (1/5) (1/4) [] (by decide +kernel) t (by norm_num; exact ha) hb z
  norm_num at h ⊢; exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem cert3 {t : ℝ} (ha : 1/6 ≤ t) (hb : t ≤ 1/2) (z : ℕ → ℤ) :
    (3/14 : ℝ) ≤ sqDist 3 t z := by
  have h := @cover_sound 3 (3/14) (1/6) [1/4] (by decide +kernel) t (by norm_num; exact ha) hb z
  norm_num at h ⊢; exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem cert4 {t : ℝ} (ha : 1/8 ≤ t) (hb : t ≤ 1/2) (z : ℕ → ℤ) :
    (3/10 : ℝ) ≤ sqDist 4 t z := by
  have h := @cover_sound 4 (3/10) (1/8) [1/6, 1/4, 3/8] (by decide +kernel) t (by norm_num; exact ha) hb z
  norm_num at h ⊢; exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem cert5 {t : ℝ} (ha : 1/10 ≤ t) (hb : t ≤ 1/2) (z : ℕ → ℤ) :
    (21/55 : ℝ) ≤ sqDist 5 t z := by
  have h := @cover_sound 5 (21/55) (1/10) [1/8, 1/6, 1/4, 3/10, 3/8] (by decide +kernel) t (by norm_num; exact ha) hb z
  norm_num at h ⊢; exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem cert6 {t : ℝ} (ha : 1/12 ≤ t) (hb : t ≤ 1/2) (z : ℕ → ℤ) :
    (40/91 : ℝ) ≤ sqDist 6 t z := by
  have h := @cover_sound 6 (40/91) (1/12) [1/10, 1/8, 1/6, 1/4, 3/10, 3/8, 5/12] (by decide +kernel) t (by norm_num; exact ha) hb z
  norm_num at h ⊢; exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem cert7 {t : ℝ} (ha : 1/14 ≤ t) (hb : t ≤ 1/2) (z : ℕ → ℤ) :
    (15/28 : ℝ) ≤ sqDist 7 t z := by
  have h := @cover_sound 7 (15/28) (1/14) [1/12, 1/10, 1/8, 1/6, 3/14, 1/4, 3/10, 5/14, 3/8, 5/12] (by decide +kernel) t (by norm_num; exact ha) hb z
  norm_num at h ⊢; exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem cert8 {t : ℝ} (ha : 1/16 ≤ t) (hb : t ≤ 1/2) (z : ℕ → ℤ) :
    (10/17 : ℝ) ≤ sqDist 8 t z := by
  have h := @cover_sound 8 (10/17) (1/16) [1/14, 1/12, 1/10, 1/8, 1/6, 3/16, 3/14, 1/4, 3/10, 5/16, 5/14, 3/8, 5/12, 7/16] (by decide +kernel) t (by norm_num; exact ha) hb z
  norm_num at h ⊢; exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem cert9 {t : ℝ} (ha : 1/18 ≤ t) (hb : t ≤ 1/2) (z : ℕ → ℤ) :
    (63/95 : ℝ) ≤ sqDist 9 t z := by
  have h := @cover_sound 9 (63/95) (1/18) [1/16, 1/14, 1/12, 1/10, 1/8, 1/6, 3/16, 3/14, 1/4, 5/18, 3/10, 5/16, 5/14, 3/8, 7/18, 5/12, 7/16] (by decide +kernel) t (by norm_num; exact ha) hb z
  norm_num at h ⊢; exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem cert10 {t : ℝ} (ha : 1/20 ≤ t) (hb : t ≤ 1/2) (z : ℕ → ℤ) :
    (57/77 : ℝ) ≤ sqDist 10 t z := by
  have h := @cover_sound 10 (57/77) (1/20) [1/18, 1/16, 1/14, 1/12, 1/10, 1/8, 3/20, 1/6, 3/16, 3/14, 1/4, 5/18, 3/10, 5/16, 7/20, 5/14, 3/8, 7/18, 5/12, 7/16, 9/20] (by decide +kernel) t (by norm_num; exact ha) hb z
  norm_num at h ⊢; exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem cert11 {t : ℝ} (ha : 1/22 ≤ t) (hb : t ≤ 1/2) (z : ℕ → ℤ) :
    (203/253 : ℝ) ≤ sqDist 11 t z := by
  have h := @cover_sound 11 (203/253) (1/22) [1/20, 1/18, 1/16, 1/14, 1/12, 1/10, 1/8, 3/22, 3/20, 1/6, 3/16, 3/14, 5/22, 1/4, 5/18, 3/10, 5/16, 7/22, 7/20, 5/14, 3/8, 7/18, 9/22, 5/12, 7/16, 9/20] (by decide +kernel) t (by norm_num; exact ha) hb z
  norm_num at h ⊢; exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem cert12 {t : ℝ} (ha : 1/24 ≤ t) (hb : t ≤ 1/2) (z : ℕ → ℤ) :
    (288/325 : ℝ) ≤ sqDist 12 t z := by
  have h := @cover_sound 12 (288/325) (1/24) [1/22, 1/20, 1/18, 1/16, 1/14, 1/12, 1/10, 1/8, 3/22, 3/20, 1/6, 3/16, 5/24, 3/14, 5/22, 1/4, 5/18, 7/24, 3/10, 5/16, 7/22, 7/20, 5/14, 3/8, 7/18, 9/22, 5/12, 7/16, 9/20, 11/24] (by decide +kernel) t (by norm_num; exact ha) hb z
  norm_num at h ⊢; exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem cert13 {t : ℝ} (ha : 1/26 ≤ t) (hb : t ≤ 1/2) (z : ℕ → ℤ) :
    (776/819 : ℝ) ≤ sqDist 13 t z := by
  have h := @cover_sound 13 (776/819) (1/26) [1/24, 1/22, 1/20, 1/18, 1/16, 1/14, 1/12, 1/10, 3/26, 1/8, 3/22, 3/20, 1/6, 3/16, 5/26, 5/24, 3/14, 5/22, 1/4, 7/26, 5/18, 7/24, 3/10, 5/16, 7/22, 9/26, 7/20, 5/14, 3/8, 7/18, 9/22, 5/12, 11/26, 7/16, 9/20, 11/24] (by decide +kernel) t (by norm_num; exact ha) hb z
  norm_num at h ⊢; exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem cert14 {t : ℝ} (ha : 1/28 ≤ t) (hb : t ≤ 1/2) (z : ℕ → ℤ) :
    (207/203 : ℝ) ≤ sqDist 14 t z := by
  have h := @cover_sound 14 (207/203) (1/28) [1/26, 1/24, 1/22, 1/20, 1/18, 1/16, 1/14, 1/12, 1/10, 3/28, 3/26, 1/8, 3/22, 3/20, 1/6, 5/28, 3/16, 5/26, 5/24, 3/14, 5/22, 1/4, 7/26, 5/18, 7/24, 3/10, 5/16, 7/22, 9/28, 9/26, 7/20, 5/14, 3/8, 7/18, 11/28, 9/22, 5/12, 11/26, 7/16, 9/20, 11/24, 13/28] (by decide +kernel) t (by norm_num; exact ha) hb z
  norm_num at h ⊢; exact h
private theorem weight_succ (n : ℕ) : weight (n+1) = weight n + ((n:ℝ)+1)^2 := by
  simp [weight, sum_range_succ]

private theorem weight_formula (n : ℕ) : 6*weight n = n*((n:ℝ)+1)*(2*(n:ℝ)+1) := by
  induction n with
  | zero => simp [weight]
  | succ n ih => rw [weight_succ]; push_cast; linarith only [ih]

private theorem weight_last {n : ℕ} (hn : 0 < n) : weight (n-1) = weight n - (n:ℝ)^2 := by
  cases n with
  | zero => omega
  | succ n => rw [weight_succ]; simp

private theorem weight_pos {n : ℕ} (hn : 0 < n) : 0 < weight n := by
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have h := weight_formula n
  have : 0 < (n:ℝ)*((n:ℝ)+1)*(2*(n:ℝ)+1) := by positivity
  linarith

private theorem mono_dist {n m : ℕ} (hm : m ≤ n) (t : ℝ) (z : ℕ → ℤ) :
    sqDist m t z ≤ sqDist n t z := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono hm)
  intros; positivity

private theorem close_coord {x : ℝ} (ha : 0 ≤ x) (hb : x ≤ 1/2) (z : ℤ) (hz : z ≠ 0) :
    1-2*x ≤ (x-z)^2-x^2 := by
  rcases lt_or_gt_of_ne hz with h|h
  · have h' : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    nlinarith [mul_nonneg ha (show 0 ≤ -(z:ℝ) by linarith), sq_nonneg ((z:ℝ)+1)]
  · have h' : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    nlinarith [mul_nonneg (show 0 ≤ (z:ℝ)-1 by linarith) (show 0 ≤ (z:ℝ)+1-2*x by linarith)]

private theorem near {n : ℕ} {t : ℝ} {z : ℕ → ℤ} (ht : 0 ≤ t) (hn : 0 < n)
    (h : (n:ℝ)*t ≤ 1/2) (hz : ∃ i ∈ Icc 1 n, z i ≠ 0) :
    1-(n:ℝ)^2/weight n ≤ sqDist n t z := by
  obtain ⟨j,hj,hz⟩ := hz
  obtain ⟨hj1,hjn⟩ := mem_Icc.mp hj
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let gain := fun i : ℕ => (((i:ℝ)+1)*t-(z (i+1):ℝ))^2 - (((i:ℝ)+1)*t)^2
  have hu (i : ℕ) (hi : i ∈ range n) : ((i:ℝ)+1)*t ≤ (n:ℝ)*t := by
    apply mul_le_mul_of_nonneg_right _ ht
    exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
  have hj' : j ∈ range n := mem_range.mpr (by omega)
  have hsingle : gain j ≤ ∑ i ∈ range n, gain i := by
    apply single_le_sum _ hj'
    intro i hi
    apply sub_nonneg.mpr
    simpa only [Int.cast_zero, sub_zero] using nearest (((i:ℝ)+1)*t) 0 (z (i+1))
      (by norm_num; linarith [show 0 ≤ ((i:ℝ)+1)*t by positivity]) (by simpa using (hu i hi).trans h)
  have hgain : 1-2*(((j:ℝ)+1)*t) ≤ gain j :=
    close_coord (by positivity) ((hu j hj').trans h) _ hz
  have hsum : ∑ i ∈ range n, gain i = sqDist n t z - weight n*t^2 := by
    simp only [gain, sqDist, weight, sum_sub_distrib, mul_pow, sum_mul]
  have hw := weight_pos hn
  have hs := sq_nonneg (weight n*t-(n:ℝ))
  rw [hsum] at hsingle
  have hh : 1-2*n*t ≤ sqDist n t z-weight n*t^2 := by linarith [hu j hj']
  rw [sub_le_iff_le_add, ←sub_le_iff_le_add', le_div_iff₀ hw]
  nlinarith [mul_nonneg (le_of_lt hw) (sub_nonneg.mpr hh)]

private theorem middle {n : ℕ} {t : ℝ} (ht : 0 < t) (h : 1/2 < (n:ℝ)*t)
    (hsmall : t < 1/28) (z : ℕ → ℤ) : 1 ≤ sqDist n t z := by
  let m := ⌊1/(2*t)⌋₊
  have hpos : 0 < 2*t := by positivity
  have hlo : (m:ℝ)*(2*t) ≤ 1 := (le_div_iff₀ hpos).mp (Nat.floor_le (by positivity))
  have hhi : 1 < ((m:ℝ)+1)*(2*t) := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
  have hm : 14 ≤ m := by
    apply Nat.le_floor
    rw [le_div_iff₀ hpos]; norm_num; linarith
  have hmn : m ≤ n := by
    by_contra! hn
    have hh : (n:ℝ) < m := by exact_mod_cast hn
    nlinarith [mul_lt_mul_of_pos_right hh ht]
  have h14 : (14:ℝ) ≤ m := by exact_mod_cast hm
  have hbound : 4*((m:ℝ)+1)^2 ≤ weight m := by
    have hpoly : 0 ≤ (m:ℝ)*(2*(m:ℝ)+1)-24*((m:ℝ)+1) := by
      nlinarith [sq_nonneg ((m:ℝ)-14)]
    nlinarith [weight_formula m, mul_nonneg hpoly (show 0 ≤ (m:ℝ)+1 by positivity)]
  calc
    1 ≤ weight m*t^2 := by
      have hs : 1 ≤ (((m:ℝ)+1)*(2*t))^2 := by nlinarith [sq_nonneg (((m:ℝ)+1)*(2*t)-1)]
      nlinarith [mul_le_mul_of_nonneg_right hbound (sq_nonneg t)]
    _ = ∑ i ∈ range m, (((i:ℝ)+1)*t)^2 := by simp [weight, mul_pow, sum_mul]
    _ ≤ sqDist m t z := by
      apply sum_le_sum
      intro i hi
      have hi' : (i:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
      simpa only [Int.cast_zero, sub_zero] using nearest (((i:ℝ)+1)*t) 0 (z (i+1))
        (by norm_num; linarith [show 0 ≤ ((i:ℝ)+1)*t by positivity]) (by norm_num; nlinarith [mul_le_mul_of_nonneg_right hi' ht.le])
    _ ≤ sqDist n t z := mono_dist hmn t z
private theorem far {n : ℕ} {t : ℝ} (hn : 10 ≤ n) (ht : 0 ≤ t) (hh : t ≤ 1/2)
    (h : 1/2 < (n:ℝ)*t) (z : ℕ → ℤ) : 1-(n:ℝ)^2/weight n ≤ sqDist n t z := by
  by_cases h14 : 14 ≤ n
  · have h1 : 1 ≤ sqDist n t z := by
      by_cases hs : 1/28 ≤ t
      · exact (by norm_num : (1:ℝ) ≤ 207/203) |>.trans ((cert14 hs hh z).trans (mono_dist h14 t z))
      · apply middle _ h (lt_of_not_ge hs)
        by_contra! ht0
        have : t = 0 := le_antisymm ht0 ht
        norm_num [this] at h
    have hw := weight_pos (by omega : 0 < n)
    linarith [show 0 ≤ (n:ℝ)^2/weight n by positivity]
  · have hh' : n ≤ 13 := by omega
    interval_cases n
    · norm_num [weight, sum_range_succ] at h ⊢; linarith [cert10 (by linarith) hh z]
    · norm_num [weight, sum_range_succ] at h ⊢; linarith [cert11 (by linarith) hh z]
    · norm_num [weight, sum_range_succ] at h ⊢; linarith [cert12 (by linarith) hh z]
    · norm_num [weight, sum_range_succ] at h ⊢; linarith [cert13 (by linarith) hh z]


private theorem reflect_dist (n : ℕ) (t : ℝ) (z : ℕ → ℤ) :
    sqDist n (1-t) (fun i => (i:ℤ)-z i) = sqDist n t z := by
  apply sum_congr rfl
  intro i hi
  push_cast; ring

private theorem unit_dist (m : ℕ) (t : ℝ) :
    sqDist (m+1) t (fun i => if i=m+1 then 1 else 0) =
      weight (m+1)*t^2+1-2*((m:ℝ)+1)*t := by
  unfold sqDist
  rw [sum_range_succ, weight_succ]
  have hsum : (∑ i ∈ range m, (((i:ℝ)+1)*t-(((if i+1=m+1 then 1 else 0) : ℤ) : ℝ))^2) = weight m*t^2 := by
    rw [weight, sum_mul]; apply sum_congr rfl
    intro i hi
    have hh := mem_range.mp hi
    simp [show i ≠ m by omega, mul_pow]
  rw [hsum]; simp; ring

private theorem attainable {n : ℕ} (hn : 2 ≤ n) : weight (n-1) ∈ scaledDistances n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let N : ℝ := (m:ℝ)+1
  let W := weight (m+1)
  have hw : 0 < W := weight_pos (by omega)
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hw' : N^2 ≤ W := by
    dsimp [W,N]; rw [weight_succ]; have : 0 ≤ weight m := by unfold weight; positivity
    linarith
  refine ⟨N/W, (fun i => if i=m+1 then 1 else 0), ⟨by positivity, (div_le_one hw).mpr (by nlinarith [sq_nonneg (N-1)])⟩, ?_, ?_⟩
  · constructor
    · exact ⟨m+1, mem_Icc.mpr ⟨by omega,le_rfl⟩, by simp⟩
    · exact ⟨m+1, mem_Icc.mpr ⟨by omega,le_rfl⟩, by simp; omega⟩
  · rw [unit_dist, weight_last (by omega)]
    change W-((m+1:ℕ):ℝ)^2 = W*(W*(N/W)^2+1-2*N*(N/W))
    push_cast; change W-N^2 = _; field_simp; ring

private theorem scaled_lower {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : q ≤ 1-(n:ℝ)^2/weight n)
    (hfar : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → 1/2 < (n:ℝ)*t → ∀ z : ℕ → ℤ, q ≤ sqDist n t z) :
    weight n*q ∈ lowerBounds (scaledDistances n) := by
  rintro d ⟨t,z,ht,hz,rfl⟩
  have half {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ 1/2) (w : ℕ → ℤ) (hw : ∃ i ∈ Icc 1 n, w i ≠ 0) :
      q ≤ sqDist n s w := by
    by_cases h : (n:ℝ)*s ≤ 1/2
    · exact hq.trans (near hs hn h hw)
    · exact hfar s hs hh (lt_of_not_ge h) w
  have lower : q ≤ sqDist n t z := by
    by_cases hh : t ≤ 1/2
    · exact half ht.1 hh z hz.1
    · rw [←reflect_dist]
      apply half (by linarith [ht.2]) (by linarith)
      obtain ⟨i,hi,hi'⟩ := hz.2
      exact ⟨i, hi, sub_ne_zero.mpr (Ne.symm hi')⟩
  exact mul_le_mul_of_nonneg_left lower (weight_pos hn).le

private theorem least (n : ℕ) (hn : 10 ≤ n) : IsLeast (scaledDistances n) (weight (n-1)) := by
  have hw := weight_pos (by omega : 0 < n)
  refine ⟨attainable (by omega), ?_⟩
  have he : weight (n-1) = weight n*(1-(n:ℝ)^2/weight n) := by
    rw [weight_last (by omega)]; field_simp
  rw [he]
  exact scaled_lower (by omega) le_rfl (fun _ => far hn)

private theorem small2 : IsLeast (scaledDistances 2) 1 := by
  have hl := scaled_lower (n := 2) (q := 1/5) (by decide) (by norm_num [weight, sum_range_succ])
    (fun t _ hh h z => cert2 (by norm_num at h; linarith) hh z)
  norm_num [weight, sum_range_succ] at hl
  refine ⟨?_, hl⟩
  refine ⟨2/5, (fun i => if 2 ≤ i then 1 else 0), ⟨by norm_num, by norm_num⟩,
    ⟨⟨2, by decide, by decide⟩, ⟨2, by decide, by decide⟩⟩, ?_⟩
  norm_num [weight, sqDist, sum_range_succ]

private theorem small3 : IsLeast (scaledDistances 3) 3 := by
  have hl := scaled_lower (n := 3) (q := 3/14) (by decide) (by norm_num [weight, sum_range_succ])
    (fun t _ hh h z => cert3 (by norm_num at h; linarith) hh z)
  norm_num [weight, sum_range_succ] at hl
  refine ⟨?_, hl⟩
  refine ⟨5/14, (fun i => if 2 ≤ i then 1 else 0), ⟨by norm_num, by norm_num⟩,
    ⟨⟨3, by decide, by decide⟩, ⟨3, by decide, by decide⟩⟩, ?_⟩
  norm_num [weight, sqDist, sum_range_succ]

private theorem small4 : IsLeast (scaledDistances 4) 9 := by
  have hl := scaled_lower (n := 4) (q := 3/10) (by decide) (by norm_num [weight, sum_range_succ])
    (fun t _ hh h z => cert4 (by norm_num at h; linarith) hh z)
  norm_num [weight, sum_range_succ] at hl
  refine ⟨?_, hl⟩
  refine ⟨3/10, (fun i => if 2 ≤ i then 1 else 0), ⟨by norm_num, by norm_num⟩,
    ⟨⟨4, by decide, by decide⟩, ⟨4, by decide, by decide⟩⟩, ?_⟩
  norm_num [weight, sqDist, sum_range_succ]

private theorem small5 : IsLeast (scaledDistances 5) 21 := by
  have hl := scaled_lower (n := 5) (q := 21/55) (by decide) (by norm_num [weight, sum_range_succ])
    (fun t _ hh h z => cert5 (by norm_num at h; linarith) hh z)
  norm_num [weight, sum_range_succ] at hl
  refine ⟨?_, hl⟩
  refine ⟨12/55, (fun i => if 3 ≤ i then 1 else 0), ⟨by norm_num, by norm_num⟩,
    ⟨⟨5, by decide, by decide⟩, ⟨5, by decide, by decide⟩⟩, ?_⟩
  norm_num [weight, sqDist, sum_range_succ]

private theorem small6 : IsLeast (scaledDistances 6) 40 := by
  have hl := scaled_lower (n := 6) (q := 40/91) (by decide) (by norm_num [weight, sum_range_succ])
    (fun t _ hh h z => cert6 (by norm_num at h; linarith) hh z)
  norm_num [weight, sum_range_succ] at hl
  refine ⟨?_, hl⟩
  refine ⟨18/91, (fun i => if 3 ≤ i then 1 else 0), ⟨by norm_num, by norm_num⟩,
    ⟨⟨6, by decide, by decide⟩, ⟨6, by decide, by decide⟩⟩, ?_⟩
  norm_num [weight, sqDist, sum_range_succ]

private theorem small7 : IsLeast (scaledDistances 7) 75 := by
  have hl := scaled_lower (n := 7) (q := 15/28) (by decide) (by norm_num [weight, sum_range_succ])
    (fun t _ hh h z => cert7 (by norm_num at h; linarith) hh z)
  norm_num [weight, sum_range_succ] at hl
  refine ⟨?_, hl⟩
  refine ⟨5/28, (fun i => if 3 ≤ i then 1 else 0), ⟨by norm_num, by norm_num⟩,
    ⟨⟨7, by decide, by decide⟩, ⟨7, by decide, by decide⟩⟩, ?_⟩
  norm_num [weight, sqDist, sum_range_succ]

private theorem small8 : IsLeast (scaledDistances 8) 120 := by
  have hl := scaled_lower (n := 8) (q := 10/17) (by decide) (by norm_num [weight, sum_range_succ])
    (fun t _ hh h z => cert8 (by norm_num at h; linarith) hh z)
  norm_num [weight, sum_range_succ] at hl
  refine ⟨?_, hl⟩
  refine ⟨5/34, (fun i => if 4 ≤ i then 1 else 0), ⟨by norm_num, by norm_num⟩,
    ⟨⟨8, by decide, by decide⟩, ⟨8, by decide, by decide⟩⟩, ?_⟩
  norm_num [weight, sqDist, sum_range_succ]

private theorem small9 : IsLeast (scaledDistances 9) 189 := by
  have hl := scaled_lower (n := 9) (q := 63/95) (by decide) (by norm_num [weight, sum_range_succ])
    (fun t _ hh h z => cert9 (by norm_num at h; linarith) hh z)
  norm_num [weight, sum_range_succ] at hl
  refine ⟨?_, hl⟩
  refine ⟨13/95, (fun i => if 4 ≤ i then 1 else 0), ⟨by norm_num, by norm_num⟩,
    ⟨⟨9, by decide, by decide⟩, ⟨9, by decide, by decide⟩⟩, ?_⟩
  norm_num [weight, sqDist, sum_range_succ]

end A059774

theorem OMA.solution : type_of% @OMA.S_oeis_a059774.main := by
  intro n hn
  by_cases h : 10 ≤ n
  · have e : OMA.S_oeis_a059774.conjecturedValue n = OMA.S_oeis_a059774.weight (n-1) := by
      unfold OMA.S_oeis_a059774.conjecturedValue
      split <;> first | rfl | omega
    rw [e]; exact A059774.least n h
  · have : n ≤ 9 := by omega
    interval_cases n
    exacts [A059774.small2, A059774.small3, A059774.small4, A059774.small5, A059774.small6,
      A059774.small7, A059774.small8, A059774.small9]
