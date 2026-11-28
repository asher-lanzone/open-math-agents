import Bridge

namespace APDegree.Thirteen

def witness : Finset ℕ :=
  {22440, 22441, 22442, 22443, 22450, 22451, 22452, 22453, 22454, 22455,
   22456, 22457, 22458, 22459, 22460, 22461, 22462, 22468, 22469,
   29542, 29543, 29549, 29550, 29551, 29552, 29553, 29554, 29555, 29556,
   29557, 29558, 29559, 29560, 29561, 29568, 29569, 29570, 29571}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem counterexample :
    38 ≤ ((Finset.range 52012).filter
      (fun x => (progressionsThrough 52011 6 x).card = 37711)).card := by
  have h : ∀ x ∈ witness, x < 52012 ∧ degree 52011 6 x = 37711 := by decide
  calc
    38 = witness.card := by decide
    _ ≤ _ := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hb, hd⟩ := h x hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hb, (card_progressionsThrough (by decide) (by omega)).trans hd⟩

end APDegree.Thirteen
