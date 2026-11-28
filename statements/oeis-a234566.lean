import Mathlib

namespace OMA.S_oeis_a234566

abbrev Point (n : ℕ) := Fin n × Fin n
abbrev Segment (n : ℕ) := Point n × Point n
abbrev Triple (n : ℕ) := Segment n × Segment n × Segment n

structure Line where
  a : ℤ
  b : ℤ
  c : ℤ

def through {n : ℕ} (s : Segment n) : Line :=
  let a : ℤ := (s.2.2.val : ℤ) - s.1.2.val
  let b : ℤ := (s.1.1.val : ℤ) - s.2.1.val
  ⟨a, b, a * s.1.1.val + b * s.1.2.val⟩

def cross (l m : Line) : ℤ := l.a*m.b - m.a*l.b

def meet (l m : Line) : ℚ × ℚ :=
  (((l.c*m.b - m.c*l.b : ℤ) : ℚ) / cross l m,
   ((l.a*m.c - m.a*l.c : ℤ) : ℚ) / cross l m)

def triangleArea (p q r : ℚ × ℚ) : ℚ :=
  |(q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)| / 2

def area (l m k : Line) : ℚ := triangleArea (meet l m) (meet m k) (meet k l)

def areas (n : ℕ) : Set ℚ := {v | ∃ t : Triple n,
  let l := through t.1
  let m := through t.2.1
  let k := through t.2.2
  cross l m ≠ 0 ∧ cross m k ≠ 0 ∧ cross k l ≠ 0 ∧ v = area l m k ∧ 0 < v}

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ a : ℕ, 0 < a ∧ IsLeast (areas n) (1 / (a : ℚ)) := by
  sorry

end OMA.S_oeis_a234566
