import OMAStatements.S_oeis_a380971

namespace OMA.S_oeis_a380971
open Polynomial

@[simp] theorem wt_zero : wt 0 = 0 := by simp [wt]
@[simp] theorem wt_even (k : ℕ) : wt (2*k) = wt k := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · simp
  · simp [wt, Nat.digits_base_mul (by decide : 1 < 2) hk]
@[simp] theorem wt_odd (k : ℕ) : wt (2*k+1) = wt k + 1 := by
  rw [show 2*k+1=1+2*k by omega]
  unfold wt; rw [Nat.digits_add 2 (by decide) 1 k (by decide) (Or.inl (by decide))]; simp [add_comm]

theorem bits {p : ℕ → Prop} (hz : p 0) (he : ∀ k, k ≠ 0 → p k → p (2*k))
    (ho : ∀ k, p k → p (2*k+1)) : ∀ k, p k := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simpa [hn] using hz
    have hd := ih (n/2) (Nat.div_lt_self (by omega) (by decide))
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simpa only [show 2*(n/2)=n by omega] using he (n/2) (by omega) hd
    · simpa only [show 2*(n/2)+1=n by omega] using ho (n/2) hd

@[simp] theorem entry_col0 (n : ℕ) : entry n 0 = 1 := by rw [entry]; simp
@[simp] theorem entry_row0 (l : ℕ) : entry 0 (l+1) = 0 := by rw [entry]; simp
@[simp] theorem coeff_col0 (n : ℕ) : coeff n 0 = 0 := by rw [coeff]; split <;> simp
@[simp] theorem coeff_row0 (l : ℕ) : coeff 0 l = 0 := by rw [coeff]; simp

theorem entry_odd (n l : ℕ) : entry (2*n+1) (l+1) = entry n (l+1) + entry n l := by
  rw [entry]; simp [show (2*n+1)/2=n by omega, show (2*n+1)%2=1 by omega]
theorem entry_even (n l : ℕ) (hn : n ≠ 0) : entry (2*n) (l+1) =
    ((wt n : ℤ) - l) * (entry n (l+1) + entry n l) := by
  rw [entry]; simp [hn, show (2*n)/2=n by omega]; ring_nf; simp

theorem coeff_odd (n j : ℕ) : coeff (2*n+1) (j+1) = coeff n j := by
  rw [coeff]; simp [show (2*n+1)/2=n by omega, show (2*n+1)%2=1 by omega]
theorem coeff_even (n j : ℕ) (hn : n ≠ 0) : coeff (2*n) (j+1) =
    (if j < wt n then ((wt n : ℤ) * (wt n).choose j) else 0) + (j+1 : ℤ)* coeff n (j+1) := by
  rw [coeff]; simp [hn]

theorem entry_high : ∀ n l, wt n < l → entry n l = 0 := by
  apply bits
  · intro l h; cases l <;> simp_all
  · intro n hn ih l h; rw [wt_even] at h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    rw [entry_even _ _ hn]; by_cases hj : j = wt n
    · simp [hj]
    · rw [ih _ h, ih _ (by omega)]; ring
  · intro n ih l h; rw [wt_odd] at h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    rw [entry_odd, ih _ (by omega), ih _ (by omega)]; simp

abbrev Poly := Polynomial ℤ

noncomputable def P (n : ℕ) : Poly := if h : n=0 then 1 else
  let p := P (n/2)
  if n%2=1 then (X+1)*p else derivative ((X+1)*p) - C (wt (n/2) : ℤ)*X^(wt (n/2))
termination_by n
decreasing_by apply Nat.div_lt_self <;> omega

@[simp] theorem P_zero : P 0 = 1 := by rw [P]; simp
@[simp] theorem P_odd (n : ℕ) : P (2*n+1) = (X+1)*P n := by
  rw [P]; simp [show (2*n+1)/2=n by omega, show (2*n+1)%2=1 by omega]
theorem P_even (n : ℕ) (hn : n ≠ 0) : P (2*n) =
    derivative ((X+1)*P n) - C (wt n : ℤ)*X^(wt n) := by rw [P]; simp [hn]

def Matches (n : ℕ) : Prop := ∀ d, (P n).coeff d = if d ≤ wt n then entry n (wt n - d) else 0

theorem matches_odd (n : ℕ) (h : Matches n) : Matches (2*n+1) := by
  intro d; rw [P_odd, add_mul, one_mul, coeff_add, wt_odd]
  cases d with
  | zero =>
    rw [coeff_X_mul_zero, h]; simp [entry_odd, entry_high n (wt n+1) (by omega)]
  | succ d =>
    rw [coeff_X_mul, h, h]; by_cases hd : d < wt n
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      have e : wt n + 1 - (d+1) = (wt n - (d+1)) + 1 := by omega
      rw [e, entry_odd, ← e, show wt n+1-(d+1)=wt n-d by omega]
    · by_cases he : d = wt n
      · subst d; simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp

theorem matches_all : ∀ n, Matches n := by
  apply bits
  · intro d; cases d <;> simp [coeff_one]
  · intro n hn ih d
    have ho := matches_odd n ih (d+1)
    rw [wt_odd] at ho
    rw [P_even _ hn, ← P_odd, coeff_sub, coeff_derivative, ho, coeff_C_mul, coeff_X_pow, wt_even]
    by_cases hd : d < wt n
    · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
      have e : wt n - d = (wt n - (d+1))+1 := by omega
      rw [show wt n+1-(d+1)=wt n-d by omega, e, entry_odd, entry_even _ _ hn]
      have t : (wt n : ℤ) - (wt n - (d+1) : ℕ) = d+1 := by omega
      rw [t]; ring
    · by_cases he : d = wt n
      · subst d; simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · exact matches_odd

theorem b_P (n : ℕ) : b n = (P n).eval 0 := by
  rw [← coeff_zero_eq_eval_zero, matches_all]; simp [b]

noncomputable def Q (n : ℕ) : Poly := (P n).comp (X-1)

theorem b_Q (n : ℕ) : b n = (Q n).eval 1 := by simp [Q, eval_comp, b_P]
@[simp] theorem Q_zero : Q 0 = 1 := by simp [Q]
@[simp] theorem Q_odd (n : ℕ) : Q (2*n+1) = X * Q n := by simp [Q, mul_comp, add_comp]
theorem Q_even (n : ℕ) (hn : n ≠ 0) : Q (2*n) = derivative (X*Q n) - C (wt n : ℤ)*(X-1)^(wt n) := by
  have h := derivative_comp ((X+1)*P n) (X-1)
  simp [mul_comp, add_comp] at h
  simp [Q, P_even n hn, sub_comp, mul_comp, pow_comp, ← h]

noncomputable def H (n : ℕ) : Poly := Q n - X^(wt n)

@[simp] theorem H_zero : H 0 = 0 := by simp [H]
theorem H_odd (n : ℕ) : H (2*n+1) = X * H n := by simp [H, pow_succ']; ring

theorem H_even (n : ℕ) (hn : n ≠ 0) : H (2*n) = derivative (X*H n) +
    C (wt n : ℤ) * (X^(wt n) - (X-1)^(wt n)) := by
  simp only [H, Q_even n hn, wt_even, mul_sub, ← pow_succ', derivative_sub, derivative_X_pow,
    Nat.add_sub_cancel, Nat.cast_succ, map_add, C_1]
  simp only [map_natCast]; ring

theorem H_coeff : ∀ n j, (H n).coeff j =
    if j < wt n then (-1 : ℤ)^(wt n-(j+1))*coeff n (j+1) else 0 := by
  apply bits
  · simp
  · intro n hn ih j
    rw [H_even _ hn, wt_even, coeff_add, coeff_derivative, coeff_X_mul, ih,
      coeff_C_mul, coeff_sub, coeff_X_pow, show (X-1 : Poly)=X+C (-1 : ℤ) by simp [sub_eq_add_neg],
      coeff_X_add_C_pow]
    by_cases hj : j < wt n
    · rw [if_pos hj, if_neg (by omega), if_pos hj, coeff_even _ _ hn, if_pos hj,
        show wt n-j = wt n-(j+1)+1 by omega, pow_succ]; ring
    · rw [if_neg hj, if_neg hj]; by_cases e : wt n = j
      · subst j; simp
      · simp [Nat.choose_eq_zero_of_lt (show wt n < j by omega), Ne.symm e]
  · intro n ih j; rw [H_odd, wt_odd, coeff_odd]; cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul, ih]; simp

theorem ones_step (w : ℕ) : 2^(w+1)-1 = 2*(2^w-1)+1 := by
  rw [pow_succ]
  have : 0 < 2^w := by positivity
  omega

theorem ones (w : ℕ) : wt (2^w-1) = w ∧ Q (2^w-1) = X^w := by
  induction w with
  | zero => simp
  | succ w ih => rw [ones_step]; simp [ih.1, ih.2, pow_succ']

theorem wt_shift (m a : ℕ) : wt (2^m*a) = wt a := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, wt_even, ih]

theorem spectral_shift (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hw : wt a = wt b) (m i : ℕ) :
    (Q (2^m*a) - Q (2^m*b)).coeff i = ((i : ℤ)+1)^m * (Q a - Q b).coeff i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, mul_assoc, Q_even _ (by positivity), Q_even _ (by positivity),
      wt_shift, wt_shift, hw, sub_sub_sub_cancel_right, ← derivative_sub, ← mul_sub,
      coeff_derivative, coeff_X_mul, ih, pow_succ]; ring

noncomputable def delta (m k : ℕ) : Poly := Q (2^m*(2*k+1)) - Q (2^m*(2^(wt k+1)-1))

theorem delta_coeff (m k i : ℕ) : (delta m k).coeff i = ((i : ℤ)+1)^m * (X*H k).coeff i := by
  have hpos : 0 < 2^(wt k) := by positivity
  unfold delta
  rw [spectral_shift _ _ (by omega) (by rw [ones_step]; omega) (by rw [wt_odd, (ones _).1]),
    Q_odd, (ones _).2, pow_succ', ← mul_sub]; rfl

theorem delta_zero (m k : ℕ) : (delta m k).coeff 0 = 0 := by simp [delta_coeff]
theorem delta_succ (m k j : ℕ) : (delta m k).coeff (j+1) =
    if j < wt k then (((j+1:ℕ):ℤ)+1)^m * coeff k (j+1) * (-1)^(wt k-(j+1)) else 0 := by
  rw [delta_coeff, coeff_X_mul, H_coeff]; split <;> ring

theorem corrected_first (m k : ℕ) : b (2^m*(2*k+1)) = b (2^m*(2^(wt k+1)-1)) + rowSum m k := by
  have hdeg : (delta m k).natDegree ≤ wt k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn; cases n with
    | zero => omega
    | succ j => rw [delta_succ, if_neg (by omega)]
  apply sub_eq_iff_eq_add'.mp
  rw [b_Q, b_Q, ← eval_sub]
  change (delta m k).eval 1 = rowSum m k
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ', rowSum,
      show Finset.Icc 1 (wt k) = Finset.Ico 1 (wt k+1) by ext; simp, Finset.sum_Ico_eq_sum_range]
  simp only [one_pow, mul_one, delta_zero, add_zero, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl; intro j hj
  rw [delta_succ, if_pos (Finset.mem_range.mp hj)]
  simp [add_comm]

#print axioms corrected_first
end OMA.S_oeis_a380971
