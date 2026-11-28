import OddMobility
import OMAStatements.S_oeis_a357409

namespace OddMobility

open Finset OMA.S_oeis_a357409

theorem isPower_iff (z : ℤ) : isPowerOfTwo z.toNat ↔ ∃ e : ℕ, z = (2:ℤ)^e := by
  simp only [isPowerOfTwo, beq_iff_eq]
  constructor
  · intro h
    have : 0 < 2^z.toNat.log2 := by positivity
    exact ⟨z.toNat.log2,(show z=(z.toNat:ℤ) by omega).trans (by exact_mod_cast h)⟩
  · rintro ⟨e,rfl⟩
    have he : ((2:ℤ)^e).toNat = (2:ℕ)^e := by norm_cast
    rw [he,Nat.log2_two_pow]

private theorem range_count (n : ℕ) (f : ℕ → Bool) :
    (List.range n).countP f = ((range n).filter fun i => f i).card := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,range_add_one,filter_insert]; split <;> simp_all

private theorem range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,sum_range_succ,ih]

theorem canonical_score (n : ℕ) (s : ℤ) : score n s = (hits n (s+n)).card := by
  classical
  unfold score
  rw [range_sum]
  have hm : ∀ x ∈ hits n (s+n), (x.2-s).toNat ∈ range n := by
    rintro ⟨i,j⟩ hx
    obtain ⟨h,_⟩ := mem_hits.mp hx
    apply mem_range.mpr
    omega
  rw [card_eq_sum_card_fiberwise (f := fun x : ℤ × ℤ => (x.2-s).toNat) hm]
  apply sum_congr rfl
  intro j hj
  rw [range_count]
  obtain hj := mem_range.mp hj
  apply card_bij (fun (i : ℕ) _ => (s+i,s+j))
  · intro i hi
    simp only [mem_filter,mem_range] at hi
    have he := (odd_sum_iff (s+i) (s+j)).mp ((isPower_iff _).mp hi.2)
    exact mem_filter.mpr ⟨mem_hits.mpr ⟨by omega,he⟩,by simp⟩
  · intro i _ i' _ h
    have := Prod.mk.inj h
    omega
  · rintro ⟨i,b⟩ hx
    obtain ⟨h,hj'⟩ := mem_filter.mp hx
    obtain ⟨hh,he⟩ := mem_hits.mp h
    change (b-s).toNat=j at hj'
    have hb : b=s+j := by omega
    let a := (i-s).toNat
    have ha : i=s+a := by dsimp [a]; omega
    refine ⟨a,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by simp [← ha,← hb]⟩
    apply (isPower_iff _).mpr
    unfold oddAt
    rw [←ha,←hb]
    exact (odd_sum_iff i b).mpr he

def copies (m : ℕ) := if isPowerOfTwo m then [m] else [m,m]
def entries (m : ℕ) := (List.range m).flatMap fun i => copies (i+1)

private theorem entries_succ (m : ℕ) : entries (m+1) = entries m ++ copies (m+1) := by
  simp [entries,List.range_succ]

private theorem entries_length (m : ℕ) :
    (entries (m+1)).length + (m+1).log2 + 1 = 2*(m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [entries_succ,List.length_append]
    have hl := Nat.log2_self_le (n := m+1) (by omega)
    have hu := Nat.lt_log2_self (n := m+1)
    by_cases h : m+2 = 2^((m+1).log2+1)
    · have he : (m+2).log2 = (m+1).log2+1 := by rw [h,Nat.log2_two_pow]
      have : isPowerOfTwo (m+2) = true := by simp only [isPowerOfTwo,beq_iff_eq,he]; exact h
      simp only [copies,this,if_true,List.length_singleton,he]
      omega
    · have he : (m+2).log2 = (m+1).log2 := (Nat.log2_eq_iff (by omega)).mpr ⟨by omega,by omega⟩
      have : isPowerOfTwo (m+2) = false := by simp only [isPowerOfTwo,beq_eq_false_iff_ne,he]; omega
      simp only [copies,this,Bool.false_eq_true,if_false,List.length_cons,List.length_nil,he]
      omega

private theorem terminal (m n : ℕ) (hle : m+1 ≤ n) (hlen : (entries (m+1)).length=n) :
    a274089 n = m+1 := by
  have prefix' : ∃ xs, entries n = entries (m+1) ++ xs := by
    clear hlen
    induction n, hle using Nat.le_induction with
    | base => exact ⟨[],by simp⟩
    | succ t _ ih =>
      obtain ⟨xs,h⟩ := ih
      exact ⟨xs ++ copies (t+1),by rw [entries_succ,h,List.append_assoc]⟩
  obtain ⟨xs,h⟩ := prefix'
  change ((entries n)[n-1]?).getD 0 = m+1
  rw [h,List.getElem?_append_left (by omega),entries_succ]
  rw [entries_succ,List.length_append] at hlen
  unfold copies at *
  split at hlen <;> rename_i he <;> simp [he] at hlen ⊢ <;>
    rw [List.getElem?_append_right (by omega)]
  · simp [show n-1-(entries m).length = 0 by omega]
  · simp [show n-1-(entries m).length = 1 by omega]

def N (k : ℕ) : ℕ := 2^(2*k+8)
def P (k : ℕ) : ℕ := 2^(2*k+7) + 2^(k+3)
def predicted (n : ℕ) : ℕ := a274089 n + 2^thresholdCount n - 1

theorem family_length (k : ℕ) : N k = 4^(k+4) := by
  unfold N
  rw [show (4:ℕ)=2^2 by decide,← pow_mul,Nat.mul_add]
  norm_num

theorem family_base (k : ℕ) : a274089 (N k) = 2^(2*k+7) + k+4 := by
  let a := 2^(2*k+7)
  have hN : N k = a*2 := by unfold N a; rw [show 2*k+8=2*k+7+1 by omega,pow_succ]
  have ha : 2*k+7 < a := Nat.lt_two_pow_self
  have hl : (a+k+4).log2 = 2*k+7 :=
    (Nat.log2_eq_iff (by omega)).mpr ⟨by change a ≤ _; omega,by rw [pow_succ]; change _ < a*2; omega⟩
  have hlen := entries_length (a+k+3)
  change (entries (a+k+4)).length + (a+k+4).log2 + 1 = 2*(a+k+4) at hlen
  rw [hl] at hlen
  exact terminal (a+k+3) (N k) (by omega) (by change (entries (a+k+4)).length=N k; omega)

theorem family_threshold (k : ℕ) : thresholdCount (N k) = k+2 := by
  unfold thresholdCount
  rw [range_count,← card_range (k+2)]
  congr 1
  ext i
  simp only [mem_filter, mem_range, decide_eq_true_eq]
  have hN : 2*k+8 < N k := Nat.lt_two_pow_self
  constructor
  · rintro ⟨_,h⟩
    by_contra! hbad
    let j := i+1+1
    have hj : k+4 ≤ j := by dsimp [j]; omega
    have hpow : N k ≤ 2^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlim : (2:ℕ)^j*2 ≤ 2^(2*j) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : j < 2^j := Nat.lt_two_pow_self
    change 2^(2*j+1) - 2^j - 1 ≤ N k at h
    rw [pow_succ] at h
    omega
  · intro hi
    refine ⟨by omega,?_⟩
    have hh : 2^(2*(i+1+1)+1) ≤ N k := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hh)

private theorem canonical_peak (k : ℕ) (s : ℤ) :
    maximizes (N k) s ↔ s + N k = P k := by
  have hn : sqLength (k+3) = (N k : ℤ) := by
    unfold N sqLength; push_cast; rw [show 2*(k+3)+2=2*k+8 by omega]
  have hp : sqCenter (k+3) = (P k : ℤ) := by
    unfold P sqCenter; push_cast; rw [show 2*(k+3)+1=2*k+7 by omega]
  have peak (p : ℤ) := power_square_unique (k+3) p
  simp only [hn,hp] at peak
  constructor
  · intro h
    have h' := h ((P k:ℤ)-N k)
    rw [canonical_score,canonical_score,sub_add_cancel] at h'
    exact (peak _).2 (le_antisymm (peak _).1 h')
  · intro he u
    rw [canonical_score,canonical_score,he]
    exact (peak _).1

theorem family_answer (k p : ℕ) : isAnswer (N k) p ↔ p = P k := by
  have hle : P k ≤ N k := by
    unfold P N
    have h : (2:ℕ)^(k+3) ≤ 2^(2*k+7) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 2*k+8=2*k+7+1 by omega,pow_succ _ (2*k+7)]
    omega
  have hpos (s : ℤ) (hm : maximizes (N k) s) : positives (N k) s = P k := by
    have := (canonical_peak k s).mp hm
    unfold positives
    omega
  constructor
  · rintro ⟨⟨s,hm,hp⟩,_⟩
    exact hp.symm.trans (hpos s hm)
  · rintro rfl
    let s := (P k:ℤ)-N k
    have hs := (canonical_peak k s).mpr (by dsimp [s]; omega)
    exact ⟨⟨s,hs,hpos s hs⟩,fun u hu => (hpos u hu).le⟩

theorem prediction_error (k : ℕ) : P k = predicted (N k) + (2^(k+2)-(k+3)) := by
  unfold predicted P
  rw [family_base,family_threshold,pow_succ _ (k+2)]
  have gap (a b : ℕ) (h : k+2 < b) : a+b*2=a+k+4+b-1+(b-(k+3)) := by omega
  exact gap _ _ Nat.lt_two_pow_self

theorem unbounded_undercount (k : ℕ) :
    ∃ n p : ℕ, n=4^(k+4) ∧ isAnswer n p ∧ predicted n + (k+1) ≤ p := by
  refine ⟨N k,P k,family_length k,(family_answer k _).mpr rfl,?_⟩
  rw [prediction_error]
  have := Nat.lt_two_pow_self (n := k)
  rw [pow_add]
  norm_num
  omega

#print axioms canonical_score
#print axioms unbounded_undercount

end OddMobility
