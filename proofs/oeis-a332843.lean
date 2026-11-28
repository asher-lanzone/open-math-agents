import OMAStatements.S_oeis_a332843

namespace SubstringSums
open OMA.S_oeis_a332843

private theorem small_or_suffix {n x k : ℕ} (lo : 10^k ≤ n) (hi : n < 10^(k+1))
    (proper : x < n) (hx : DecimalSubstring n x) : 10*x ≤ n ∨ x = n % 10^k := by
  obtain ⟨_, r, hr⟩ := hx
  let w := Nat.log 10 x + 1
  change n / 10^r % 10^w = x at hr
  cases r with
  | succ r =>
    left
    have hpow : 10 ≤ (10:ℕ)^(r+1) := by
      exact le_trans (by decide : 10 ≤ 10^1) (Nat.pow_le_pow_right (by decide) (by omega))
    have h₁ : x ≤ n / 10^(r+1) := hr ▸ Nat.mod_le _ _
    have h₂ := Nat.mul_div_le n (10^(r+1))
    calc
      10*x ≤ 10^(r+1) * (n / 10^(r+1)) := Nat.mul_le_mul hpow h₁
      _ ≤ n := h₂
  | zero =>
    simp only [pow_zero, Nat.div_one] at hr
    rcases lt_trichotomy w k with h | h | h
    · left
      have hx' : x < 10^w := hr ▸ Nat.mod_lt _ (by positivity)
      calc
        10*x ≤ 10^(w+1) := by rw [pow_succ]; omega
        _ ≤ 10^k := Nat.pow_le_pow_right (by decide) h
        _ ≤ n := lo
    · exact Or.inr (by simpa [h] using hr.symm)
    · have hn : n < 10^w := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) h)
      rw [Nat.mod_eq_of_lt hn] at hr
      omega

/-- At least two summands must be the entire suffix following the leading digit. -/
theorem forced_suffix {n a b c : ℕ}
    (ha : DecimalSubstring n a) (hb : DecimalSubstring n b) (hc : DecimalSubstring n c)
    (hs : n = a + b + c) :
    let s := n % 10^Nat.log 10 n
    (a = s ∧ b = s) ∨ (a = s ∧ c = s) ∨ (b = s ∧ c = s) := by
  have ha' := ha.1
  have hb' := hb.1
  have hc' := hc.1
  have lo := Nat.pow_log_le_self 10 (x := n) (by omega)
  have hi := Nat.lt_pow_succ_log_self (b := 10) (by decide) n
  let p := 10^Nat.log 10 n
  have hrem := Nat.mod_lt n (show 0 < p by dsimp [p]; positivity)
  have hdiv : 1 ≤ n / p := (Nat.le_div_iff_mul_le (by dsimp [p]; positivity)).mpr (by simpa [p] using lo)
  have hplace : p ≤ p * (n / p) := by simpa using Nat.mul_le_mul_left p hdiv
  have hsum := Nat.mod_add_div n p
  have A := small_or_suffix lo hi (show a < n by omega) ha
  have B := small_or_suffix lo hi (show b < n by omega) hb
  have C := small_or_suffix lo hi (show c < n by omega) hc
  change _ ∨ a = n % p at A
  change _ ∨ b = n % p at B
  change _ ∨ c = n % p at C
  change (_ ∧ b = n % p) ∨ (_ ∧ c = n % p) ∨ (_ ∧ c = n % p)
  dsimp only [p] at *
  omega

/-- The existence test and the unordered triple are determined by the parent alone. -/
theorem membership_iff (n : ℕ) :
    (∃ a b c, Decomposition n a b c) ↔
    let s := n % 10^Nat.log 10 n
    Decomposition n s s (n - 2*s) := by
  dsimp only
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hs⟩
    rcases forced_suffix ha hb hc hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e : n - 2*(n % 10^Nat.log 10 n) = c := by omega
      exact ⟨ha, hb, e ▸ hc, by omega⟩
    · have e : n - 2*(n % 10^Nat.log 10 n) = b := by omega
      exact ⟨ha, hc, e ▸ hb, by omega⟩
    · have e : n - 2*(n % 10^Nat.log 10 n) = a := by omega
      exact ⟨hb, hc, e ▸ ha, by omega⟩
  · intro h
    exact ⟨_, _, _, h⟩

end SubstringSums

theorem OMA.solution : type_of% @OMA.S_oeis_a332843.main := by
  intro n a b c ⟨⟨ha, hb, hc, hs⟩, _⟩
  rcases SubstringSums.forced_suffix ha hb hc hs with h | h | h
  · exact Or.inl (h.1.trans h.2.symm)
  · exact Or.inr (Or.inl (h.1.trans h.2.symm))
  · exact Or.inr (Or.inr (h.1.trans h.2.symm))
