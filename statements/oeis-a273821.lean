import Mathlib

namespace OMA.S_oeis_a273821

abbrev Marker := Polynomial ℚ
abbrev Series := PowerSeries Marker

/-- Insert the remaining letters, from largest to smallest, into the reversed word `w`.
The prefix before the insertion is the reversed suffix following the new minimum.
It must increase to avoid 123. While the largest letters still avoid 132 it must
also decrease to earn the next marker. Once 132 occurs it cannot disappear. -/
noncomputable def extensions : ℕ → List ℕ → Bool → Marker
  | 0, _, _ => 1
  | n+1, w, live => ∑ i ∈ Finset.range (w.length+1),
      if (w.take i).Pairwise (· < ·) then
        if live = true ∧ (w.take i).Pairwise (· > ·) then
          Polynomial.X * extensions n (w.insertIdx i n) true
        else extensions n (w.insertIdx i n) false
      else 0

noncomputable def A : Series := PowerSeries.mk fun n =>
  if n = 0 then 0 else extensions n [] true

noncomputable def cat : Series :=
  PowerSeries.map (Nat.castRingHom Marker) PowerSeries.catalanSeries

noncomputable def y : Series := PowerSeries.C Polynomial.X

theorem main :
    let x : Series := PowerSeries.X
    (A - (cat - 1)) * (1 - 2*x*y) * (1 - y + x*y^2) =
      (1-y)*(1-x*y)*(1-(1-x*y)*cat) := by
  sorry

end OMA.S_oeis_a273821
