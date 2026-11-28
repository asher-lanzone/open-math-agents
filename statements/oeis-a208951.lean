import Mathlib

namespace OMA.S_oeis_a208951

open Set
abbrev Plane := ℝ × ℝ
abbrev Grid (n : ℕ) := Fin n × Fin n

def point {n} (p : Grid n) : Plane := (p.1.val, p.2.val)

def hull {n} (σ : Equiv.Perm (Fin n)) : Set Plane :=
  convexHull ℝ (range fun i => point (i, σ i))

noncomputable def latticePoints (n : ℕ) (s : Set Plane) : Finset (Grid n) := by
  classical exact Finset.univ.filter fun p => point p ∈ s

/-- Normalized lattice area (twice Euclidean area by Pick's theorem). The closed
count is I+B, so adding the interior count gives 2I+B. Lower-dimensional hulls have area zero. -/
noncomputable def twiceArea {n} (σ : Equiv.Perm (Fin n)) : ℕ := by
  classical exact if interior (hull σ) = ∅ then 0 else
    (latticePoints n (hull σ)).card + (latticePoints n (interior (hull σ))).card - 2

theorem main : ∀ n : ℕ, 4 ≤ n →
    IsGreatest (range (twiceArea (n := n))) (2*(n-2)^2+2) := by sorry

end OMA.S_oeis_a208951
