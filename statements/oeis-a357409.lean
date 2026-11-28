import Mathlib

namespace OMA.S_oeis_a357409

def isPowerOfTwo (m : ℕ) : Bool := m == 2 ^ m.log2

def oddAt (s : ℤ) (i : ℕ) : ℤ := 2 * (s + i) + 1

/-- Count each pair of distinct entries once, with the smaller index first. -/
def score (n : ℕ) (s : ℤ) : ℕ :=
  ((List.range n).map fun j =>
    (List.range j).countP fun i =>
      isPowerOfTwo ((oddAt s i + oddAt s j).toNat)).sum

/-- The first `(-s).toNat` offsets have negative odd values, truncated at `n`. -/
def positives (n : ℕ) (s : ℤ) : ℕ := n - (-s).toNat

def maximizes (n : ℕ) (s : ℤ) : Prop := ∀ u : ℤ, score n u ≤ score n s

def isAnswer (n p : ℕ) : Prop :=
  (∃ s : ℤ, maximizes n s ∧ positives n s = p) ∧
  ∀ u : ℤ, maximizes n u → positives n u ≤ p

/-- One-based A274089: list each positive integer once if it is a power of two,
and twice otherwise. The first `n` integers supply at least `n` entries. -/
def a274089 (n : ℕ) : ℕ :=
  (((List.range n).flatMap fun i =>
    if isPowerOfTwo (i+1) then [i+1] else [i+1,i+1])[n-1]?).getD 0

/-- Count the positive solutions. The threshold is greater than `k`, so no
solution is lost by counting only `k = 1, …, n`. -/
def thresholdCount (n : ℕ) : ℕ :=
  (List.range n).countP fun i =>
    let k := i + 1
    decide (2^(2*(k+1)+1) - 2^(k+1) - 1 ≤ n)

theorem main : ∀ n : ℕ, 0 < n →
    isAnswer n (a274089 n + 2 ^ thresholdCount n - 1) := by sorry

end OMA.S_oeis_a357409
