import Mathlib

namespace OMA.S_oeis_a320410

/-- Prefix one partial quotient to a numerator-denominator pair. -/
def push (a : ℕ) (v : ℕ × ℕ) : ℕ × ℕ := (a * v.1 + v.2, v.1)

/-- The first column of the finite continued-fraction matrix product. -/
def continuant (w : List ℕ) : ℕ × ℕ := w.foldr push (1, 0)

/-- Euclidean simple continued fraction of `p/q`; zero denominator terminates it. -/
def digits (p q : ℕ) : List ℕ :=
  if h : q = 0 then [] else p / q :: digits q (p % q)
termination_by q
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- Hanna's PARI iteration: multiply each digit by six, evaluate, divide by four,
then take the canonical finite simple continued fraction. -/
def step (w : List ℕ) : List ℕ :=
  let v := continuant (w.map (6 * ·))
  digits v.1 (4 * v.2)

def iterate : ℕ → List ℕ
  | 0 => [1]
  | i + 1 => step (iterate i)

/-- A partial denominator of the limit, expressed by eventual agreement at index `n`. -/
def Stable (n a : ℕ) : Prop := ∃ N, ∀ i ≥ N, (iterate i)[n]? = some a

/-- Tristan Cam's printed congruence in A320410, with the entry's offset zero
and its restriction to positive `k`. -/
theorem main : ∀ n : ℕ,
    (∀ k : ℕ, 0 < k → n % (2 ^ (k + 3)) = 2 ^ (k + 2) → Stable n (5 * 24 ^ k)) ∧
    ((¬ ∃ k : ℕ, 0 < k ∧ n % (2 ^ (k + 3)) = 2 ^ (k + 2)) → Stable n 1) := by
  sorry

end OMA.S_oeis_a320410
