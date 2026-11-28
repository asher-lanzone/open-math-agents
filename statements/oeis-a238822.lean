import Mathlib

namespace OMA.S_oeis_a238822

noncomputable def angle (n : ℕ) : ℝ := 2 * Real.pi / (3*n)

noncomputable def offset (n i : ℕ) : ℝ := Real.cos (angle n * i)

/-- The first two normal projections in a frame at angles `θ`, `θ + 2π/3`,
and `θ + 4π/3`. The third projection is the negative sum of the first two. -/
noncomputable def frame (n g : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let θ := angle n * g
  let x := Real.cos θ*p.1 + Real.sin θ*p.2
  let y := -Real.sin θ*p.1 + Real.cos θ*p.2
  (x,(-x + Real.sqrt 3*y)/2)

/-- Slice the closed unit disk by the line through the two polygon vertices
whose labels differ from the normal's label by `±i`, modulo `3*n`. -/
def chord (n g : ℕ) (axis : Fin 3) (i : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1^2 + p.2^2 ≤ 1 ∧
    (let u := frame n g p
     if axis = 0 then u.1 else if axis = 1 then u.2 else -u.1-u.2) = offset n i}

def isTriangle (n g : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  let A := chord n g 0 t.1
  let B := chord n g 1 t.2.1
  let C := chord n g 2 t.2.2
  0 < t.1 ∧ 2*t.1 < 3*n ∧ 0 < t.2.1 ∧ 2*t.2.1 < 3*n ∧
  0 < t.2.2 ∧ 2*t.2.2 < 3*n ∧
  (A ∩ B).Nonempty ∧ (B ∩ C).Nonempty ∧ (C ∩ A).Nonempty ∧ ¬ (A ∩ B ∩ C).Nonempty

/-- For odd `n`, the normal labels of an equilateral triangle are uniquely
`g`, `g+n`, `g+2*n` with `0 ≤ g < n`. Each of its three chords has one
positive index strictly less than `3*n/2`. -/
noncomputable def triangleCount (n : ℕ) : ℕ :=
  Nat.card {s : Fin n × (ℕ × ℕ × ℕ) // isTriangle n s.1 s.2}

theorem main : ∀ n : ℕ, Odd n → triangleCount n = n*(n+1)^3/2 - 3*n^2 := by
  sorry

end OMA.S_oeis_a238822
