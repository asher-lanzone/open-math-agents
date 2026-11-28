import Mathlib

namespace OMA.S_oeis_a025358

/-- Each sorted quadruple counts once, including when two entries agree. -/
noncomputable def representations (n : ℕ) : ℕ :=
  Nat.card {q : ℕ × ℕ × ℕ × ℕ //
    0 < q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ q.2.2.2 ∧
    q.1^2 + q.2.1^2 + q.2.2.1^2 + q.2.2.2^2 = n}

/-- Israel's conjecture on the even entries of OEIS A025358. The three families
starting at exponent one in the source start here at their first even term. -/
theorem main :
    ∀ n : ℕ, 2 ∣ n → (representations n = 2 ↔
      ∃ s ∈ ([34,36,50,54,68,74,86,94,116] : List ℕ), ∃ k : ℕ, n=4^k*s) := by
  sorry

end OMA.S_oeis_a025358
