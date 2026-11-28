import Bridge

namespace APDegree

theorem equal_degree_multiplicity (N m v : ℕ) (hm : 1 ≤ m) :
    ((Finset.range (N + 1)).filter
      (fun x => (progressionsThrough N m x).card = v)).card ≤ 2*m*(m+1) := by
  have hset :
      (Finset.range (N+1)).filter (fun x => (progressionsThrough N m x).card = v) =
      (Finset.range (N+1)).filter (fun x => degree N m x = v) := by
    apply Finset.filter_congr
    intro x hx
    have hxN := Finset.mem_range.mp hx
    rw [card_progressionsThrough (by omega) (by omega)]
  rw [hset]
  exact level_bound N m v hm

end APDegree
