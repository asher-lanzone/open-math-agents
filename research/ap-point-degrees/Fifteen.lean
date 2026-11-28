import Bridge

namespace APDegree.Fifteen

def witness : Finset ℕ :=
  {91910, 91911, 91912, 91920, 91921, 91923, 91924, 91925, 91926, 91927,
   91928, 91929, 91930, 91931, 91932, 91933, 91934, 91935, 91940, 91941,
   91942, 91943, 98276, 98277, 98278, 98279, 98284, 98285, 98286, 98287,
   98288, 98289, 98290, 98291, 98292, 98293, 98294, 98295, 98296, 98298,
   98299, 98307, 98308, 98309}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem lower_bound :
    44 ≤ ((Finset.range 190220).filter
      (fun x => (progressionsThrough 190219 7 x).card = 138424)).card := by
  have h : ∀ x ∈ witness, x < 190220 ∧ degree 190219 7 x = 138424 := by decide
  calc
    44 = witness.card := by decide
    _ ≤ _ := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hb, hd⟩ := h x hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hb, (card_progressionsThrough (by decide) (by omega)).trans hd⟩

#print axioms lower_bound

end APDegree.Fifteen
