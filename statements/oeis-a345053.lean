import Mathlib

namespace OMA.S_oeis_a345053

/-- `m(m+1)/2` is a multiple of `n` precisely when `2n` divides `m(m+1)`. -/
def firstTri (n m : ℕ) : Prop :=
  0 < m ∧ 2 * n ∣ m * (m + 1) ∧
    ∀ t : ℕ, 0 < t → 2 * n ∣ t * (t + 1) → m ≤ t

/-- A345053: the proposed shapes of the zeros of the Dirichlet inverse of A011772.
The convolution identity uniquely specifies its inverse on the positive integers. -/
theorem main : ∀ (f : ℕ → ℕ) (g : ℕ → ℤ),
    (∀ n > 0, firstTri n (f n)) →
    (∀ n > 0, ∑ d ∈ n.divisors, (f (n / d) : ℤ) * g d = if n = 1 then 1 else 0) →
    ∀ n > 0, g n = 0 →
    (∃ i : ℕ, n = 2 ^ i) ∨
    (∃ i p : ℕ, p.Prime ∧ n = 2 ^ i * p) ∨
    (∃ i p q : ℕ, p.Prime ∧ q.Prime ∧ n = 2 ^ i * p * q) ∨
    (∃ p : ℕ, p.Prime ∧ n = 7 ^ 2 * p) := by
  sorry

end OMA.S_oeis_a345053
