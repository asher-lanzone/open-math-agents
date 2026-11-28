import Mathlib

namespace OMA.S_oeis_a380971

def wt (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- Coefficient of x^k in the row polynomial R(n,x) of A380971. -/
def coeff (n k : ℕ) : ℤ :=
  if h : n = 0 then 0
  else if k = 0 then 0
  else if n % 2 = 1 then coeff (n / 2) (k - 1)
  else (if k ≤ wt (n / 2) then (wt (n / 2) * (wt (n / 2)).choose (k-1) : ℕ) else 0) +
    (k : ℤ) * coeff (n / 2) k
termination_by n
decreasing_by all_goals apply Nat.div_lt_self <;> omega

/-- Array defining A380944, with its odd-row recurrence substituted into the even row. -/
def entry (n k : ℕ) : ℤ :=
  if k = 0 then 1
  else if h : n = 0 then 0
  else (if n % 2 = 1 then 1 else (wt (n / 2) : ℤ) - k + 1) *
    (entry (n / 2) k + entry (n / 2) (k - 1))
termination_by n
decreasing_by all_goals apply Nat.div_lt_self <;> omega

def b (n : ℕ) : ℤ := entry n (wt n)

def stirlingSum (m r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1 - r), Nat.stirlingSecond (r + i) r

/-- The defining closed form in A380179, over the rationals to preserve the factorial quotients. -/
def triangle (n k : ℕ) : ℚ :=
  -(Nat.choose (n+1) k : ℚ) + ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (i+2),
    ((i+1 : ℕ) : ℚ) ^ (n-i+j) * (-1 : ℚ) ^ (k-i) /
      (Nat.factorial j * Nat.factorial (k-i) : ℕ)

def rowSum (m k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (wt k), ((i+1 : ℕ) : ℤ)^m * coeff k i * (-1)^(wt k-i)

def signedSum (n k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2^(n+1)), if wt i ≤ k+1 then
    coeff i (k+1) * (if (wt i + 1) % 2 = k % 2 then 1 else -1) else 0

/-- The three displayed identities under “Conjectures” in A380971. -/
theorem main :
    (∀ m k : ℕ, b (2^m*(2*k+1)) = b (2^m*(2^wt k-1)) + rowSum m k) ∧
    (∀ m n : ℕ, b (2^m*(2^n-1)) =
      ((n+1 : ℕ) : ℤ)^m - (n * n.factorial * stirlingSum m (n+1) : ℕ)) ∧
    (∀ n k : ℕ, k < n → triangle n k = (signedSum n k : ℚ)) := by
  sorry

end OMA.S_oeis_a380971
