import Std

namespace PermutationPlot

abbrev Steps := List (Nat × Nat)

def width (s : Steps) := (s.map Prod.fst).sum
def height (s : Steps) := (s.map Prod.snd).sum

def twiceUnder : Steps → Nat
  | [] => 0
  | (w,d) :: s => w * d + 2 * w * height s + twiceUnder s

theorem corner_chain_bound (s : Steps)
    (pos : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2) :
    width s + height s ≤ twiceUnder s + 1 := by
  induction s with
  | nil => decide
  | cons p s ih =>
    obtain ⟨w,d⟩ := p
    obtain ⟨hw,hd⟩ := pos (w,d) (by simp)
    have hr : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2 :=
      fun p hp => pos p (by simp [hp])
    have hrect : w + d ≤ w*d + 1 := by
      cases w <;> cases d <;> simp_all [Nat.succ_mul, Nat.mul_succ] <;> omega
    have hind := ih hr
    cases s with
    | nil => simpa [width, height, twiceUnder] using hrect
    | cons q t =>
      have hq := (hr q (by simp)).2
      have hh : 0 < height (q :: t) := by simp [height]; omega
      have hcross : 0 < 2 * w * height (q :: t) :=
        Nat.mul_pos (Nat.mul_pos (by decide) hw) hh
      change w + width (q :: t) + (d + height (q :: t)) ≤
        w*d + 2*w*height (q :: t) + twiceUnder (q :: t) + 1
      omega

theorem pick_count_bound (n A I B contacts : Int)
    (pick : A + 2 = 2 * I + B)
    (inside : I + B - contacts ≤ (n - 2) * (n - 2))
    (onBoundary : contacts ≤ B) (four : contacts ≤ 4) :
    A ≤ 2 * ((n - 2) * (n - 2)) + 2 := by
  omega

theorem pick_count_equality (n A I B contacts : Int)
    (pick : A + 2 = 2 * I + B)
    (inside : I + B - contacts ≤ (n - 2) * (n - 2))
    (onBoundary : contacts ≤ B) (four : contacts ≤ 4)
    (sharp : A = 2 * ((n - 2) * (n - 2)) + 2) :
    contacts = 4 ∧ B = 4 ∧ I = (n - 2) * (n - 2) := by
  omega

theorem square_witness (n : Int) :
    2 * ((n - 2) * (n - 2) + 1) = 2 * n * n - 8 * n + 10 := by
  grind

#print axioms pick_count_bound
#print axioms corner_chain_bound
#print axioms pick_count_equality
#print axioms square_witness

end PermutationPlot
