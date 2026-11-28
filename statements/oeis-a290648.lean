import Mathlib

namespace OMA.S_oeis_a290648

abbrev Vertex := ℤ × ℤ

structure Face where
  x : ℤ
  y : ℤ
  down : Bool
  deriving DecidableEq, Repr

def vertices (f : Face) : Finset Vertex :=
  {(f.x + 1, f.y), (f.x, f.y + 1),
    if f.down then (f.x + 1, f.y + 1) else (f.x, f.y)}

def incident (v : Vertex) : Finset Face :=
  {⟨v.1, v.2, false⟩, ⟨v.1-1, v.2, false⟩, ⟨v.1, v.2-1, false⟩,
   ⟨v.1-1, v.2-1, true⟩, ⟨v.1-1, v.2, true⟩, ⟨v.1, v.2-1, true⟩}

/-- Nonempty polyiamonds are precisely the sets grown by shared edges. -/
inductive Animal : Finset Face → Prop
  | single (f : Face) : Animal {f}
  | grow {s : Finset Face} {g f : Face} : Animal s → g ∈ s → f ∉ s →
      ((vertices g) ∩ (vertices f)).card = 2 → Animal (insert f s)

def layer (s : Finset Face) : Finset Face :=
  ((s.biUnion vertices).biUnion incident) \ s

/-- A067628, using the Harary–Harborth minimum edge-perimeter theorem. -/
def edgeMinimum (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    let c := (6*n-1).sqrt+1
    if c % 2 = n % 2 then c else c+1

/-- Majenz's area-zero convention encloses a lattice vertex with six faces. -/
def minimumLayer (n b : ℕ) : Prop :=
  if n = 0 then b = 6 else
    (∃ s, Animal s ∧ s.card = n ∧ (layer s).card = b) ∧
    ∀ s, Animal s → s.card = n → b ≤ (layer s).card

theorem main : ∀ n, minimumLayer n (2 * edgeMinimum n + 6) := by sorry

end OMA.S_oeis_a290648
