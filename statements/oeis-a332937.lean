import Mathlib

/-!
# Primitive rows of the Wythoff array

Clark Kimberling posed both conjectures in 2020 at https://oeis.org/A332937.
The array formula is A035513. A332938 lists the primitive rows.
-/

namespace OMA.S_oeis_a332937
open scoped goldenRatio
open Finset Filter Topology
noncomputable section

def beatty (n : ℕ) := ⌊(n:ℝ)*φ⌋₊
def wythoff (n k : ℕ) := Nat.fib (k+1)*beatty n + (n-1)*Nat.fib k
def g (n : ℕ) := Nat.gcd (wythoff n 1) (wythoff n 2)
def primitiveCount (N : ℕ) := ((Icc 1 N).filter fun n ↦ g n = 1).card

theorem main :
    (∀ n ≥ 1, ∀ k ≥ 1, Nat.gcd (wythoff n k) (wythoff n (k+1)) = g n) ∧
    (∃ n ≥ 1, ∀ i < 5, g (n+i) = 1) ∧
    (∀ n ≥ 1, ∃ i < 6, g (n+i) ≠ 1) ∧
    (∃ c : ℝ, Tendsto (fun N : ℕ ↦ (primitiveCount N:ℝ)/N) atTop (𝓝 c)) := by
  sorry

end
end OMA.S_oeis_a332937
