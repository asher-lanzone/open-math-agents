import OMAStatements.S_oeis_a345053

open OMA.S_oeis_a345053
open scoped Pointwise

private theorem triExists (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ 2*n ∣ m*(m+1) :=
  ⟨2*n, by omega, dvd_mul_right _ _⟩

private def f (n : ℕ) : ℕ :=
  if h : 0 < n then Nat.find (triExists n h) else 0

private lemma first_spec (n : ℕ) (hn : 0 < n) : firstTri n (f n) := by
  rw [f, dif_pos hn]
  exact ⟨(Nat.find_spec (triExists n hn)).1, (Nat.find_spec (triExists n hn)).2,
    fun _ ht hd => Nat.find_min' _ ⟨ht, hd⟩⟩

private lemma first_value {n m u : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hs : 2*n ∣ m*(m+1)) (hu : IsPrimePow u) (h : u ∣ 2*n) (he : m+1 = u) :
    f n = m := by
  have F := first_spec n hn
  apply le_antisymm (F.2.2 m hm hs)
  have hf := F.1
  rcases ((show (f n).Coprime (f n + 1) by simp).isPrimePow_dvd_mul hu).mp
    (h.trans F.2.1) with hd | hd
  · have := Nat.le_of_dvd hf hd; omega
  · have := Nat.le_of_dvd (Nat.succ_pos _) hd; omega

private def ar : ArithmeticFunction ℤ := ⟨fun n => f n, by simp [f]⟩

private lemma f_one : f 1 = 1 :=
  first_value (u := 2) (by decide) (by decide) (by decide) Nat.prime_two.isPrimePow
    (by decide) rfl

private noncomputable abbrev arInv : Invertible (ar 1) := by
  have he : ar 1 = 1 := by change (f 1 : ℤ) = 1; rw [f_one]; norm_num
  rw [he]
  exact ⟨1, by simp, by simp⟩

private noncomputable def g : ArithmeticFunction ℤ := ArithmeticFunction.dirichletInverse ar arInv

private lemma convEq (n : ℕ) :
    ∑ d ∈ n.divisors, (f (n / d) : ℤ) * g d = if n = 1 then 1 else 0 := by
  have H := congrArg (fun b : ArithmeticFunction ℤ => b n)
    (ArithmeticFunction.self_mul_dirichletInverse ar arInv)
  change (ar * g) n = (1 : ArithmeticFunction ℤ) n at H
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun x y => ar x * g y),
    ArithmeticFunction.one_apply] at H
  exact H

private def box (a b : ℕ) : Finset ℕ :=
  ((Finset.range (a+1)).image (fun i => 2^i)) *
    ((Finset.range (b+1)).image (fun j => 257^j))

private lemma box_eq (a b : ℕ) : (2^a*257^b : ℕ).divisors = box a b := by
  rw [Nat.divisors_mul, Nat.divisors_prime_pow Nat.prime_two,
    Nat.divisors_prime_pow (by norm_num : Nat.Prime 257)]
  simp [box, Finset.map_eq_image]

private def fs (a b : ℕ) := if b = 0 then 2^(a+1)-1 else 257^b-1

private lemma f_table (a b : ℕ) (ha : a ≤ 6) (hb : b ≤ 3) :
    f (2^a*257^b) = fs a b := by
  have pos : 0 < 2^a*257^b := by positivity
  by_cases h : b = 0
  · subst b
    apply first_value (u := 2^(a+1)) pos
    · simp [fs]
    · interval_cases a <;> decide
    · exact Nat.prime_two.isPrimePow.pow (by omega)
    · simp [pow_succ, Nat.mul_comm]
    · simp [fs]; omega
  · apply first_value (u := 257^b) pos
    · simp only [fs, if_neg h]; interval_cases b <;> omega
    · interval_cases a <;> interval_cases b <;> first | omega | decide
    · exact (by norm_num : Nat.Prime 257).isPrimePow.pow h
    · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    · have hp : 0 < 257^b := by positivity
      simp only [fs, if_neg h]; omega

private def gs (a b : ℕ) : ℤ :=
  let rows : List (List ℤ) := [[1,-3,2,0,0,0,0], [-256,1280,-2048,1024,0,0,0],
    [-512,-128512,651264,-1046528,524288,0,0],
    [64768,-848128,-63969280,331090944,-534773760,268435456,0]]
  (rows[b]!).getD a 0

private def coord2 (n : ℕ) : ℕ := padicValNat 2 n
private def coord257 (n : ℕ) : ℕ := padicValNat 257 n

private lemma g_table (a b : ℕ) (ha : a ≤ 6) (hb : b ≤ 3) :
    g (2^a*257^b) = gs a b := by
  let n := 2^a*257^b
  have hn : 0 < n := by dsimp [n]; positivity
  have eqn := convEq n
  rw [← Finset.sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩),
    Nat.div_self hn, f_one, Nat.cast_one, one_mul] at eqn
  have hbox : n.divisors = box a b := box_eq a b
  rw [hbox] at eqn
  have hcoords (d : ℕ) (hd : d ∈ (box a b).erase n) :
      ∃ i ≤ a, ∃ j ≤ b, d = 2^i * 257^j := by
    rcases Finset.mem_mul.mp (Finset.mem_of_mem_erase hd) with ⟨u, hu, v, hv, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    exact ⟨i, by simpa using hi, j, by simpa using hj, rfl⟩
  have coordOK : ∀ i : Fin 7, ∀ j : Fin 4,
      coord2 (2^(i:ℕ)*257^(j:ℕ)) = i ∧ coord257 (2^(i:ℕ)*257^(j:ℕ)) = j := by decide +kernel
  have hsum := Finset.sum_congr (s₁ := (box a b).erase n)
    (f := fun d => (f (n/d) : ℤ) * g d) rfl (g := fun d =>
    (fs (a - coord2 d) (b - coord257 d) : ℤ) * gs (coord2 d) (coord257 d)) (fun d hd => by
      obtain ⟨i, hi, j, hj, rfl⟩ := hcoords d hd
      have ci := coordOK ⟨i, by omega⟩ ⟨j, by omega⟩
      change coord2 (2^i*257^j) = i ∧ coord257 (2^i*257^j) = j at ci
      simp only [ci.1, ci.2]
      have he : n / (2^i * 257^j) = 2^(a-i) * 257^(b-j) := by
        apply Nat.div_eq_of_eq_mul_left (by positivity)
        dsimp [n]
        rw [← Nat.sub_add_cancel hi, ← Nat.sub_add_cancel hj]
        simp [pow_add]; ring
      have dec : i+j < a+b := by
        by_contra! h
        obtain rfl : i = a := by omega
        obtain rfl : j = b := by omega
        exact (Finset.ne_of_mem_erase hd) rfl
      rw [he, f_table _ _ (by omega) (by omega), g_table i j (by omega) (by omega)])
  rw [hsum] at eqn
  have check : ∀ i : Fin 7, ∀ j : Fin 4,
      (∑ d ∈ (box i j).erase (2^(i:ℕ)*257^(j:ℕ)),
        (fs (i - coord2 d) (j - coord257 d) : ℤ) * gs (coord2 d) (coord257 d)) + gs i j =
        if 2^(i:ℕ)*257^(j:ℕ) = 1 then 1 else 0 := by decide +kernel
  exact add_left_cancel (eqn.trans (check ⟨a, by omega⟩ ⟨b, by omega⟩).symm)
termination_by a+b
decreasing_by omega

private lemma ord_prime {p : ℕ} (hp : p.Prime) : p.factorization 257 ≤ 1 := by
  by_cases h : p = 257
  · subst p; simp [Nat.Prime.factorization_self hp]
  · simp [hp.factorization, Finsupp.single_eq_of_ne (Ne.symm h)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a345053.main) := by
  intro H
  let n : ℕ := 2^6 * 257^3
  have hz : g n = 0 := (g_table 6 3 (by decide) (by decide)).trans (by decide)
  have hv : n.factorization 257 = 3 := by
    change (2^6*257^3 : ℕ).factorization 257 = 3
    rw [Nat.factorization_mul (a := 2^6) (b := 257^3) (by decide) (by decide)]
    rw [Nat.prime_two.factorization_pow, Nat.Prime.factorization_pow (by norm_num : Nat.Prime 257)]
    simp
  have v2 (i : ℕ) : (2^i : ℕ).factorization 257 = 0 := by
    simp [Nat.prime_two.factorization_pow]
  rcases H f g first_spec (fun m _ => convEq m) n (by decide) hz with h | h | h | h
  · obtain ⟨i, hi⟩ := h
    rw [hi, v2] at hv; contradiction
  · obtain ⟨i, p, hp, hi⟩ := h
    rw [hi, Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply, v2] at hv
    have := ord_prime hp; omega
  · obtain ⟨i, p, q, hp, hq, hi⟩ := h
    rw [hi, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) hp.ne_zero)
      hq.ne_zero, Finsupp.add_apply, Nat.factorization_mul (by positivity) hp.ne_zero,
      Finsupp.add_apply, v2] at hv
    have := ord_prime hp; have := ord_prime hq; omega
  · obtain ⟨p, _, hi⟩ := h
    exact (by decide : ¬ 49 ∣ n) ⟨p, hi⟩
