import Mathlib

namespace OMA.S_oeis_a058953

/-- A058933 counts integers up to `k` with as many prime factors as `k`,
counting prime factors with multiplicity. -/
def rank (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter fun j => j.primeFactorsList.length = k.primeFactorsList.length).card

/-- Nomoto's conjecture in the comment on OEIS A058953. A040069 consists
of primes modulo which 15 is a cube. The hypothesis restricts to terms
of A058953; the source explicitly excludes `p = 2` from this rule. -/
theorem main :
    ∀ p x m : ℕ, p.Prime → 2 < p → m ≤ 1 →
      (p * 2 ^ x).divisors.card = rank (p * 2 ^ x) + m →
      (m = 0 ↔ ∃ a : ℕ, a ^ 3 ≡ 15 [MOD p]) := by
  sorry

end OMA.S_oeis_a058953
