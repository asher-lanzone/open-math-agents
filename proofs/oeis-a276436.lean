import OMAStatements.S_oeis_a276436

open OMA.S_oeis_a276436

namespace A276436Proof

private def coeff : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, e => if e = 0 then 1 else 0
  | h+1, s, v, e => ∑ b ∈ Finset.range (v+1), if s*b ≤ e then
      v.choose b * coeff h (s+1) ((s+1)*b) (e-s*b) else 0

private def count : ℕ → ℕ
  | 0 => 0
  | n+1 => coeff (n+1) 1 1 n

private noncomputable def normalized : ℕ → ℕ → Polynomial ℕ
  | 0, _ => 1
  | h+1, s => Polynomial.X^s * (normalized h (s+1))^(s+1) + 1

private theorem factor (h s : ℕ) : nested h s = Polynomial.X * normalized h s := by
  induction h generalizing s with
  | zero => simp [nested, normalized]
  | succ h ih => rw [nested, ih, normalized, mul_pow, pow_succ Polynomial.X s]; ring

private theorem expansion (h s v e : ℕ) :
    ((normalized h s)^v).coeff e = coeff h s v e := by
  induction h generalizing s v e with
  | zero => simp [normalized, coeff, Polynomial.coeff_one]
  | succ h ih =>
    rw [normalized, add_pow, Polynomial.finsetSum_coeff, coeff]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [one_pow, mul_one, mul_pow, ← pow_mul, Polynomial.coeff_mul_natCast,
      Polynomial.coeff_X_pow_mul', ih]
    split <;> simp_all [Nat.mul_comm]

private theorem root_count (e : ℕ) : a (e+1) = coeff (e+1) 1 1 e := by
  rw [a, factor, Polynomial.X_mul, Polynomial.coeff_mul_X]
  simpa using expansion (e+1) 1 1 e


private theorem no_slots (h s e : ℕ) : coeff h s 0 e = if e = 0 then 1 else 0 := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih => simp [coeff, ih]

private theorem no_excess (h s v : ℕ) (hs : 0 < s) : coeff h s v 0 = 1 := by
  cases h with
  | zero => rfl
  | succ h =>
    rw [coeff, Finset.sum_eq_single 0]
    · simp [no_slots]
    · intro b _ hb
      have hb' : 0 < s*b := Nat.mul_pos hs (Nat.pos_of_ne_zero hb)
      simp [Nat.not_le_of_gt hb']
    · simp

private theorem stable (h t s v e : ℕ) (hs : 0 < s) (he : e ≤ h) :
    coeff (h+t) s v e = coeff h s v e := by
  induction h generalizing s v e with
  | zero => have := Nat.eq_zero_of_le_zero he; subst e; simp [no_excess, hs, coeff]
  | succ h ih =>
    rw [show h+1+t = (h+t)+1 by omega, coeff, coeff]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hz : b = 0
    · simp [hz, no_slots]
    by_cases hb' : s*b ≤ e
    · have hpos := Nat.mul_pos hs (Nat.pos_of_ne_zero hz)
      simp only [if_pos hb']
      rw [ih (s+1) _ _ (by omega) (by omega)]
    · simp [hb']

theorem coefficient_stable (n h : ℕ) (hh : n ≤ h) : (nested h 1).coeff n = a n := by
  cases n with
  | zero => rw [factor, Polynomial.X_mul]; simp [a, nested]
  | succ e =>
    rw [factor, Polynomial.X_mul, Polynomial.coeff_mul_X, root_count]
    rw [show (normalized h 1).coeff e = coeff h 1 1 e by simpa using expansion h 1 1 e]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hh
    exact stable (e+1) t 1 1 e (by decide) (by omega)

private theorem branch_pos {h s v e b : ℕ} (hb : b ≤ v) (he : s*b ≤ e)
    (hr : 0 < coeff h (s+1) ((s+1)*b) (e-s*b)) : 0 < coeff (h+1) s v e := by
  unfold coeff
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => if s*j ≤ e then
    v.choose j * coeff h (s+1) ((s+1)*j) (e-s*j) else 0)
    (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hb)))
  simpa [he] using Nat.mul_pos (Nat.choose_pos hb) hr

private theorem stop_pos (h s v : ℕ) : 0 < coeff h s v 0 := by
  induction h generalizing s v with
  | zero => simp [coeff]
  | succ h ih =>
    apply branch_pos (b := 0) (by omega) (by simp)
    simpa using ih (s+1) 0

private def branches (marks : Finset ℕ) (j : ℕ) : ℕ := if j ∈ marks then 2 else 1

private theorem plan_pos (marks : Finset ℕ) (k h s v : ℕ) (hh : k ≤ h)
    (hv : branches marks s ≤ v) :
    0 < coeff h (s+1) v (∑ i ∈ Finset.range k, (s+i+1) * branches marks (s+i)) := by
  induction k generalizing h s v with
  | zero => simpa using stop_pos h (s+1) v
  | succ k ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      apply branch_pos hv (by omega)
      rw [Nat.add_sub_cancel]
      have hnext : branches marks (s+1) ≤ (s+1+1) * branches marks s := by
        unfold branches
        split <;> split <;> omega
      simpa only [Nat.add_right_comm s 1, ← Nat.add_assoc] using ih h (s+1) _ (by omega) hnext

private def tri (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, (i+1)

private theorem tri_succ (k : ℕ) : tri (k+1) = tri k + (k+1) := by
  simp [tri, Finset.sum_range_succ]

private theorem le_tri (k : ℕ) : k ≤ tri k := by
  induction k with
  | zero => simp [tri]
  | succ k ih => rw [tri_succ]; omega

private theorem marked_pos (k : ℕ) (marks : Finset ℕ)
    (hs : marks ⊆ Finset.range k) (hz : 0 ∉ marks) :
    0 < count (tri k + (∑ i ∈ marks, (i+1)) + 1) := by
  let e := tri k + (∑ i ∈ marks, (i+1))
  have h := plan_pos marks k (e+1) 0 1 (by dsimp [e]; have := le_tri k; omega)
    (by simp [branches, hz])
  have hw (i : ℕ) : (i+1)*branches marks i = (i+1) + (if i ∈ marks then i+1 else 0) := by
    by_cases hi : i ∈ marks
    · simp [branches, hi, Nat.mul_two]
    · simp [branches, hi]
  simpa [count, Nat.zero_add, hw, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hs, tri, e] using h

private theorem single_mark (k r : ℕ) (hr : 2 ≤ r) (hk : r ≤ k) :
    0 < count (tri k + r + 1) := by
  have h := marked_pos k {r-1} (by simp; omega) (by simp; omega)
  simpa only [Finset.sum_singleton, Nat.sub_add_cancel (show 1 ≤ r by omega)] using h

private theorem two_marks (k r : ℕ) (hr : 3 ≤ r) (hk : r ≤ k) :
    0 < count (tri k + (2+r) + 1) := by
  have h := marked_pos k {1, r-1} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp; omega) (by simp; omega)
  simpa [Finset.sum_insert, show 1 ≠ r-1 by omega, Nat.sub_add_cancel (show 1 ≤ r by omega)] using h

private theorem covered (k e : ℕ) (lo : 8 ≤ e) (hi : e ≤ tri k + 1) : 0 < count (e+1) := by
  induction k with
  | zero => simp [tri] at hi; omega
  | succ k ih =>
    rw [tri_succ] at hi
    by_cases h : e ≤ tri k + 1
    · exact ih h
    by_cases small : k ≤ 3
    · interval_cases k <;> norm_num [tri, Finset.sum_range_succ] at hi <;>
        interval_cases e <;> decide
    have h4 : 4 ≤ k := by omega
    let r := e - tri k
    have he : e = tri k + r := by dsimp [r]; omega
    rw [he]
    by_cases hr : r ≤ k
    · exact single_mark k r (by omega) hr
    by_cases hr' : r = k+1
    · have hh := two_marks k (k-1) (by omega) (by omega)
      rwa [show 2 + (k-1) = r by omega] at hh
    · have hh := two_marks k k (by omega) (by omega)
      rwa [show 2+k = r by omega] at hh

end A276436Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a276436.main := by
  intro n h hh
  rw [A276436Proof.coefficient_stable n h hh]
  cases n with
  | zero => simp [a, nested]
  | succ e =>
    rw [A276436Proof.root_count]
    change A276436Proof.count (e+1) = 0 ↔ _
    by_cases h : e ≤ 7
    · interval_cases e <;> decide
    · have hpos := A276436Proof.covered e e (by omega) (by have := A276436Proof.le_tri e; omega)
      omega
