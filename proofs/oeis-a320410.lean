import OMAStatements.S_oeis_a320410

namespace Hanna

open OMA.S_oeis_a320410

def Good (w : List ℕ) : Prop := w ≠ [] ∧ ∀ x ∈ w, 0 < x

def block (c : ℕ) : List ℕ := [1, 1, 1, c]

theorem digits_cons (p q : ℕ) (h : q ≠ 0) :
    digits p q = p/q :: digits q (p%q) := by rw [digits.eq_def, dif_neg h]

theorem digits_stop (p : ℕ) : digits p 0 = [] := by rw [digits.eq_def, dif_pos rfl]

theorem digits_push (a p q : ℕ) (h : q < p) :
    digits (a * p + q) p = a :: digits p q := by
  rw [digits.eq_def, dif_neg (by omega : p ≠ 0)]
  rw [Nat.mul_comm a p, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.mul_add_mod,
    Nat.mod_eq_of_lt h, Nat.add_zero]

theorem digits_prefix (w : List ℕ) (hw : ∀ a ∈ w, 0 < a)
    (p q : ℕ) (hq : 0 < q) (hp : q < p) :
    let v := w.foldr push (p,q)
    digits v.1 v.2 = w ++ digits p q := by
  have aux : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) →
      let v := l.foldr push (p,q)
      0 < v.2 ∧ v.2 < v.1 ∧ digits v.1 v.2 = l ++ digits p q := by
    intro l; induction l with
    | nil => exact fun _ => ⟨hq, hp, rfl⟩
    | cons a l ih =>
      intro ha
      obtain ⟨h₂,h₁,he⟩ := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      have hapos := ha a List.mem_cons_self
      simp only [List.foldr_cons, push, List.cons_append]
      refine ⟨by omega, by nlinarith, ?_⟩
      rw [digits_push _ _ _ h₁, he]
  exact (aux w hw).2.2

theorem scaled_bounds (w : List ℕ) (hw : Good w) :
    let v := continuant (w.map (6 * ·))
    0 < 4 * v.2 ∧ 4 * v.2 < v.1 := by
  have pos : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) →
      0 < (continuant (l.map (6 * ·))).1 := by
    intro l; induction l with
    | nil => decide
    | cons a l ih =>
      intro ha
      have h := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      have h' := ha a List.mem_cons_self
      change 0 < 6 * a * (continuant (l.map (6 * ·))).1 + _
      positivity
  obtain ⟨hne, hw⟩ := hw
  cases w with
  | nil => contradiction
  | cons a l =>
    have h := pos l (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have h' := hw a List.mem_cons_self
    change 0 < 4 * (continuant (l.map (6 * ·))).1 ∧
      4 * (continuant (l.map (6 * ·))).1 <
        6 * a * (continuant (l.map (6 * ·))).1 + _
    constructor <;> nlinarith

theorem digits_good (p q : ℕ) (hq : 0 < q) (hp : q ≤ p) : Good (digits p q) := by
  rw [digits.eq_def, dif_neg (by omega : q ≠ 0)]
  refine ⟨by simp, ?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Nat.div_pos hp hq
  · by_cases hz : p % q = 0
    · simp [hz, digits.eq_def] at hx
    · exact (digits_good q (p % q) (by omega) (Nat.mod_lt _ hq).le).2 x hx
termination_by q
decreasing_by exact Nat.mod_lt _ hq

theorem good_step {w : List ℕ} (hw : Good w) : Good (step w) :=
  digits_good _ _ (scaled_bounds w hw).1 (scaled_bounds w hw).2.le

theorem block_good {c : ℕ} (hc : 0 < c) (w : List ℕ) (hw : Good w) :
    Good (block c ++ w) := by
  refine ⟨by simp [block], ?_⟩
  intro x hx
  simp only [block, List.cons_append, List.nil_append, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | hx <;> first | decide | exact hc | exact hw.2 _ hx

/-- Both sides of Hanna's matrix identity act identically on every column `(p,q)`,
without a scalar factor or a coprimality hypothesis. -/
theorem block_identity (c p q : ℕ) :
    let v := ((block c).map (6 * ·)).foldr push (p,q)
    (v.1,4*v.2) = (block 5 ++ block (24*c)).foldr push (p,4*q) := by
  simp [block, push]
  constructor <;> ring

theorem step_block (c : ℕ) (hc : 0 < c) (w : List ℕ) (hw : Good w) :
    step (block c ++ w) = block 5 ++ block (24*c) ++ step w := by
  let v := continuant (w.map (6 * ·))
  have id := block_identity c v.1 v.2
  have e₁ := congrArg Prod.fst id
  have e₂ := congrArg Prod.snd id
  trans digits ((block 5 ++ block (24*c)).foldr push (v.1,4*v.2)).1
    ((block 5 ++ block (24*c)).foldr push (v.1,4*v.2)).2
  · exact congrArg₂ digits e₁ e₂
  apply digits_prefix
  · intro a ha
    simp [block] at ha
    omega
  · exact (scaled_bounds w hw).1
  · exact (scaled_bounds w hw).2

def tag (j : ℕ) : ℕ := 5 * 24 ^ (j+1).factorization 2

theorem tag_even (j : ℕ) : tag (2*j) = 5 := by
  simp [tag, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*j+1)]

theorem tag_odd (j : ℕ) : tag (2*j+1) = 24 * tag j := by
  unfold tag
  rw [show 2*j+1+1 = 2*(j+1) by omega, Nat.factorization_mul (by decide) (by omega)]
  simp [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two, pow_add]
  ring

def blocks : ℕ → List ℕ
  | 0 => []
  | k+1 => blocks k ++ block (tag k)

theorem prefix_double (k : ℕ) (w : List ℕ) (hw : Good w) :
    step (blocks k ++ w) = blocks (2*k) ++ step w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    have h : 0 < tag k := by unfold tag; positivity
    rw [blocks, List.append_assoc, ih _ (block_good h w hw), step_block _ h _ hw,
      show 2*(k+1) = (2*k+1)+1 by omega, blocks, blocks, tag_even, tag_odd]
    simp [List.append_assoc]

theorem iterate_prefix (j : ℕ) :
    ∃ w, Good w ∧ iterate (3+j) = blocks (2^j) ++ w := by
  induction j with
  | zero =>
    refine ⟨[1,1,1,264,3], ?_, ?_⟩
    · simp [Good]
    · have h₁ : iterate 1 = [1,2] := by
        change digits 6 4 = _
        repeat rw [digits_cons _ _ (by decide)]
        rw [digits_stop]
      have h₂ : iterate 2 = [1,1,1,11,2] := by
        rw [iterate, h₁]
        change digits 73 48 = _
        repeat rw [digits_cons _ _ (by decide)]
        rw [digits_stop]
      change step (iterate 2) = _
      rw [h₂]
      simp only [pow_zero, blocks, tag, zero_add, Nat.factorization_one, Finsupp.zero_apply,
        mul_one, List.nil_append]
      change digits 181248 117652 = [1,1,1,5,1,1,1,264,3]
      repeat rw [digits_cons _ _ (by decide)]
      rw [digits_stop]
  | succ j ih =>
    obtain ⟨w, hw, he⟩ := ih
    refine ⟨step w, good_step hw, ?_⟩
    change step (iterate (3+j)) = _
    rw [he, prefix_double _ _ hw, pow_succ, Nat.mul_comm 2]

def coefficient (n : ℕ) : ℕ :=
  if 4 ∣ n+1 then 5 * 24 ^ ((n+1)/4).factorization 2 else 1

theorem blocks_length (k : ℕ) : (blocks k).length = 4*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [blocks, block, ih]; omega

theorem blocks_digit (k n : ℕ) (hn : n < 4*k) :
    (blocks k)[n]? = some (coefficient n) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [blocks]
    by_cases h : n < 4*k
    · rw [List.getElem?_append_left (by simpa [blocks_length] using h)]
      exact ih h
    · rw [List.getElem?_append_right (by rw [blocks_length]; omega), blocks_length]
      have hr : n - 4*k < 4 := by omega
      generalize he : n - 4*k = r at *
      interval_cases r
      · simp [block, coefficient, show ¬4 ∣ n+1 by omega]
      · simp [block, coefficient, show ¬4 ∣ n+1 by omega]
      · simp [block, coefficient, show ¬4 ∣ n+1 by omega]
      · simp [block, coefficient, tag, show 4 ∣ n+1 by omega,
          show (n+1)/4 = k+1 by omega]

theorem stabilized (n : ℕ) : Stable n (coefficient n) := by
  refine ⟨3+n, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = 3+j := ⟨i-3, by omega⟩
  obtain ⟨w, _, he⟩ := iterate_prefix j
  have hp : j < 2^j := Nat.lt_two_pow_self
  have hn : n < 4*2^j := by omega
  rw [he, List.getElem?_append_left (by rw [blocks_length]; exact hn)]
  exact blocks_digit _ _ hn

theorem stable_unique {n a b : ℕ} (ha : Stable n a) (hb : Stable n b) : a = b := by
  obtain ⟨N,h⟩ := ha
  obtain ⟨M,g⟩ := hb
  exact Option.some.inj ((h (max N M) (le_max_left ..)).symm.trans
    (g (max N M) (le_max_right ..)))

end Hanna

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a320410.main) := by
  intro h
  have hp := (h 8).1 1 (by decide) (by decide)
  have hc := Hanna.stabilized 8
  have he := Hanna.stable_unique hp hc
  norm_num [Hanna.coefficient] at he
