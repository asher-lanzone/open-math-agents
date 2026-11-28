import Mathlib

namespace OMA.S_oeis_a224292

abbrev Word := List Nat

inductive Direction where
  | up
  | down
deriving DecidableEq, Repr

def Direction.matches : Direction → Nat → Nat → Bool
  | .up, x, y => decide (x < y)
  | .down, x, y => decide (y < x)

/-- Sum over positions, giving the scoring function the letter and strictly later positions. -/
def sumPositions (f : Nat → Word → Nat) : Word → Nat
  | [] => 0
  | x :: s => f x s + sumPositions f s

def quadPositions (d : Direction) (w : Word) : Nat :=
  sumPositions (fun a s =>
    sumPositions (fun b t => if a < b then
      sumPositions (fun c u => if b < c then
        u.countP (fun e => decide (b < e) && d.matches c e)
        else 0) t
      else 0) s) w

def permutations (n : Nat) := (List.range n).permutations'

def actual (n : Nat) := ((permutations n).map fun w =>
    if quadPositions .up w = 0 ∧ quadPositions .down w = 1 then 1 else 0).sum

def P {R : Type*} [CommRing R] (x : R) : R :=
  1 - 10*x + 29*x^2 - 24*x^3 + 4*x^4

def Q {R : Type*} [CommRing R] (x : R) : R :=
  1 - 7*x + 12*x^2 - 4*x^3

def L₁ (n u v w z : ℚ) : ℚ :=
  3*(n+2)*(n-4)*u - (17*n^2-58*n+75)*v - 3*(n^2-8*n+18)*w + (n-3)*(n-5)*z

def L₂ (n u v w : ℚ) : ℚ :=
  (n-4)*(n+2)*(14*n-37)*u - 6*(14*n^3-86*n^2+185*n-140)*v + (n-4)*(n-2)*(14*n-23)*w

noncomputable def series : PowerSeries ℚ :=
  PowerSeries.mk fun n => (actual n : ℚ)

theorem main :
    (∃ d : PowerSeries ℚ, d^2 = 1 - 6*PowerSeries.X + PowerSeries.X^2 ∧
      PowerSeries.coeff 0 d = 1 ∧
      8*PowerSeries.X^2*series = P PowerSeries.X - Q PowerSeries.X*d) ∧
    ∀ n : ℕ, 3 ≤ n →
      L₁ n (actual n) (actual (n-1)) (actual (n-2)) (actual (n-3)) = 0 ∧
      L₂ n (actual n) (actual (n-1)) (actual (n-2)) = 0 := by
  sorry

end OMA.S_oeis_a224292
