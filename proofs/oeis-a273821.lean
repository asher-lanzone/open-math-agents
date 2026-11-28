import OMAStatements.S_oeis_a273821

namespace A273821
open OMA.S_oeis_a273821 Finset PowerSeries

private def Label (w : List ℕ) (h : ℕ) :=
  h ≤ w.length ∧ ∀ i ≤ w.length, (w.take i).Pairwise (· < ·) ↔ i ≤ h

private theorem dual {w : List ℕ} (h : w.Pairwise (· < ·)) :
    w.Pairwise (· > ·) ↔ w.length ≤ 1 := by
  cases w with
  | nil => simp
  | cons a w =>
    cases w with
    | nil => simp
    | cons b t =>
      have hab : a < b := (List.pairwise_cons.mp h).1 _ (by simp)
      simp [List.pairwise_cons, show ¬ a > b by omega]

private theorem label_insert {w : List ℕ} {h m i : ℕ} (hw : Label w h)
    (hm : ∀ a ∈ w, m < a) (hi : i ≤ h) :
    Label (w.insertIdx i m) (if i=0 then h+1 else i) := by
  have hil := hi.trans hw.1
  have len := List.length_insertIdx_of_le_length hil m
  have hlen := hw.1
  cases i with
  | zero =>
    simp only [List.insertIdx_zero, if_true]
    constructor
    · simpa
    · intro s hs
      cases s with
      | zero => simp
      | succ s =>
        have hl : s ≤ w.length := by simpa using hs
        simp only [List.take_succ_cons, List.pairwise_cons, Nat.add_le_add_iff_right]
        rw [(hw.2 s hl)]
        exact and_iff_right (fun a ha => hm a (List.mem_of_mem_take ha))
  | succ i =>
    simp only [Nat.succ_ne_zero, if_false]
    refine ⟨by omega, ?_⟩
    intro s hs
    by_cases hh : s ≤ i+1
    · rw [List.take_insertIdx_eq_take_of_le _ _ _ _ hh, hw.2 _ (by omega)]
      omega
    · simp only [hh, iff_false]
      intro hp
      let v := w.insertIdx (i+1) m
      have hvs : s ≤ v.length := hs
      have hp' : (v.take s).Pairwise (· < ·) := hp
      have h0 : 0 < (v.take s).length := by simp [List.length_take]; omega
      have h1 : i+1 < (v.take s).length := by simp [List.length_take]; omega
      have bad := List.pairwise_iff_getElem.mp hp' 0 (i+1) h0 h1 (by omega)
      have hpos : 0 < w.length := by omega
      have lo := hm w[0] (List.getElem_mem (by omega))
      simp [v, List.getElem_insertIdx_of_lt] at bad
      omega

private noncomputable def V : ℕ → ℕ → Bool → Marker
  | 0, _, _ => 1
  | n+1, j, b => ∑ i ∈ range (j+2),
      let d := if i=0 then j+1 else i-1
      if b = true ∧ i ≤ 1 then Polynomial.X * V n d true else V n d false

private theorem counts (n : ℕ) (w : List ℕ) (j : ℕ) (b : Bool)
    (hw : Label w (j+1)) (hm : ∀ a ∈ w, n ≤ a) : extensions n w b = V n j b := by
  induction n generalizing w j b with
  | zero => rfl
  | succ n ih =>
    rw [extensions, V]
    have hl := hw.1
    have cut : range (j+2) ⊆ range (w.length+1) := range_mono (by omega)
    refine (sum_subset cut ?_).symm.trans (sum_congr rfl ?_)
    · intro i hin hout
      have a := mem_range.mp hin
      have c : ¬ i < j+2 := fun h => hout (mem_range.mpr h)
      rw [if_neg (fun h => by have := (hw.2 i (by omega)).mp h; omega)]
    · intro i hi
      have hile : i ≤ j+1 := by have := mem_range.mp hi; omega
      have hin : i ≤ w.length := by omega
      have hp := (hw.2 i hin).mpr hile
      simp only [if_pos hp, dual hp, List.length_take, Nat.min_eq_left hin]
      have hc := label_insert hw hm hile
      let d := if i=0 then j+1 else i-1
      have hd : d+1 = (if i=0 then j+1+1 else i) := by dsimp [d]; split <;> omega
      have hc' : Label (w.insertIdx i n) (d+1) := hd ▸ hc
      have hn : ∀ a ∈ w.insertIdx i n, n ≤ a := by
        intro a ha
        rcases List.eq_or_mem_of_mem_insertIdx ha with rfl | ha
        · exact le_rfl
        · exact Nat.le_of_lt (hm _ ha)
      rw [ih _ d true hc' hn, ih _ d false hc' hn]

private theorem V_step (n j : ℕ) (b : Bool) :
    V (n+1) j b =
      (if b then Polynomial.X * (V n (j+1) true + V n 0 true)
       else V n (j+1) false + V n 0 false) +
      ∑ i ∈ range j, V n (i+1) false := by
  cases b <;> simp [V, sum_range_succ' (n:=j+1), sum_range_succ' (n:=j), mul_add,
    add_comm, add_assoc, add_left_comm]

private theorem root (n : ℕ) : extensions (n+1) [] true = Polynomial.X * V n 0 true := by
  have h : Label [n] 1 := by
    constructor <;> simp
    intro i hi; interval_cases i <;> simp
  simpa [extensions] using congrArg (Polynomial.X * ·) (counts n [n] 0 true h (by simp))

private noncomputable abbrev x : Series := PowerSeries.X
private noncomputable def z : Series := x*y
private noncomputable def G (j : ℕ) : Series := cat^(j+2)
private noncomputable def B (j : ℕ) : Series := PowerSeries.mk fun n => V n j true

private theorem quad : cat = 1 + x*cat^2 := by
  simpa [cat, mul_comm, add_comm] using
    (congrArg (PowerSeries.map (Nat.castRingHom Marker))
      PowerSeries.catalanSeries_sq_mul_X_add_one).symm

private theorem G_step (j : ℕ) :
    G j = 1+x*(G (j+1)+G 0+∑ i ∈ range j, G (i+1)) := by
  induction j with
  | zero =>
    simp [G]
    linear_combination (cat+1)*quad
  | succ j ih =>
    rw [sum_range_succ]
    simp only [G, pow_succ] at *
    linear_combination ih + cat^j*cat^2*quad

private theorem G_coeff (n j : ℕ) : coeff n (G j) = V n j false := by
  induction n generalizing j with
  | zero => rw [G_step]; simp [V]
  | succ n ih =>
    rw [G_step, V_step]; simp [coeff_one, coeff_succ_X_mul, ih]

private theorem B_step (j : ℕ) :
    B j = 1 + x*(y*(B (j+1) + B 0) + ∑ i ∈ range j, G (i+1)) := by
  ext n : 1
  cases n with
  | zero => simp [B,V]
  | succ n => simp [B, V_step, coeff_one, coeff_succ_X_mul, y, coeff_C_mul, G_coeff]

private theorem B_linear (j : ℕ) :
    B j = cat^(j+1) - x*cat^2 + z*(B 0+B (j+1)) := by
  unfold z
  have eq := G_step j
  have bs := B_step j
  simp only [G, pow_succ] at eq bs
  linear_combination bs - eq + cat^(j+1)*quad

private noncomputable def error (j : ℕ) : Series :=
  (1-z)*(1-z*cat)*B j - (1-z)*cat^(j+1) - (1-z*cat)*(z*B 0 - x*cat^2)

private theorem error_step (j : ℕ) : error j = z*error (j+1) := by
  unfold error
  linear_combination (1-z)*(1-z*cat)*B_linear j

private theorem error_zero (j : ℕ) : error j = 0 := by
  ext n : 1
  suffices h : coeff n (error j) = 0 by simpa using h
  induction n generalizing j with
  | zero => rw [error_step]; simp [z,mul_assoc]
  | succ n ih =>
    rw [error_step,z,mul_assoc,coeff_succ_X_mul]
    simp [y,coeff_C_mul,ih]

private theorem B_root :
    (1-2*z)*(1-z*cat)*B 0 = (1-z)*cat - (1-z*cat)*x*cat^2 := by
  have h := error_zero 0
  simp only [error, Nat.zero_add, pow_one] at h
  linear_combination h

private theorem A_eq : A = z*B 0 := by
  ext n : 1
  cases n with
  | zero => simp [A,z,mul_assoc]
  | succ n => simp [A,z,mul_assoc,coeff_succ_X_mul,y,coeff_C_mul,B,root]

theorem result :
    (A - (cat - 1)) * (1 - 2*x*y) * (1 - y + x*y^2) =
      (1-y)*(1-x*y)*(1-(1-x*y)*cat) := by
  rw [A_eq]
  have r := B_root
  unfold z at *
  linear_combination x*y*(1-y+x*y*cat)*r +
    x*y*(B 0*(2*x^2*y^3-x*y^2) - cat^2*x^2*y^2 + 2*x*y^2 - 2*y + 1)*quad

end A273821

theorem OMA.solution : type_of% @OMA.S_oeis_a273821.main := A273821.result
