import Mathlib

namespace OMA.S_oeis_a157615

abbrev Cell := ℕ × ℕ
def Neighbor (a b : ℕ) : Prop := a+1 = b ∨ b+1 = a
def H (a b : Cell) : Prop := Neighbor a.1 b.1 ∧ a.2 = b.2
def V (a b : Cell) : Prop := Neighbor a.2 b.2 ∧ a.1 = b.1

structure Path (n l : ℕ) where
  atTime : ℕ → Cell
  bound : ∀ t < l, (atTime t).1 < n ∧ (atTime t).2 < n
  unique : ∀ i < l, ∀ j < l, atTime i = atTime j → i = j
  phase : ℕ
  step : ∀ t, t+1 < l →
    if (t+phase)%2 = 0 then H (atTime t) (atTime (t+1)) else V (atTime t) (atTime (t+1))

def wilson (n : ℕ) : ℕ :=
  if n=1 then 1 else if n%2=0 then n^2-n+2 else n^2-2*n+4

theorem main : ∀ n : ℕ, 0 < n → IsGreatest {l : ℕ | Nonempty (Path n l)} (wilson n) := by
  sorry

end OMA.S_oeis_a157615
