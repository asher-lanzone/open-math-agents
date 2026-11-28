import Prediction
import OMAStatements.S_oeis_a357574

namespace OddMobility

namespace A
export OMA.S_oeis_a357409 (score isAnswer maximizes positives isPowerOfTwo oddAt)
end A
namespace M
export OMA.S_oeis_a357574 (score powerCount a)
end M

private theorem score_eq (n : ℕ) (s : ℤ) : M.score n s = A.score n s := by
  unfold M.score A.score
  congr 1
  apply List.map_congr_left
  intro j _
  have aux (xs : List ℕ) : (xs.map (fun i => M.powerCount (4*s+2*((i+j+1:ℕ):ℤ)))).sum =
      xs.countP (fun i => A.isPowerOfTwo ((A.oddAt s i + A.oddAt s j).toNat)) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have he : 4*s+2*((i+j+1:ℕ):ℤ) = A.oddAt s i + A.oddAt s j := by unfold A.oddAt; push_cast; ring
      simp only [List.map_cons,List.sum_cons,List.countP_cons]
      rw [ih,he]
      unfold M.powerCount A.isPowerOfTwo
      simp only [beq_iff_eq]
      split <;> omega
  exact aux _

theorem all_lengths_positive (n : ℕ) (hn : 1 ≤ n) :
    A.isAnswer n (winner n).toNat := by
  obtain ⟨hlo,hhi,hmax⟩ := winner_spec n hn
  let s₀ := winner n-n
  have he : s₀+n=winner n := by dsimp [s₀]; omega
  have hs : A.maximizes n s₀ := by
    intro s
    rw [canonical_score,canonical_score,he]
    exact (hmax _).1
  refine ⟨⟨s₀,hs,?_⟩,?_⟩
  · unfold A.positives
    omega
  · intro u hu
    have hc := hu s₀
    rw [canonical_score,canonical_score,he] at hc
    have ht := (hmax (u+n)).2 (le_antisymm (hmax _).1 hc)
    unfold A.positives
    omega

theorem all_lengths_max (n : ℕ) (hn : 1 ≤ n) :
    (M.a n : ℤ) = value n (winner n) := by
  obtain ⟨hlo,hhi,hmax⟩ := winner_spec n hn
  have hg : IsGreatest (Set.range (M.score n)) (hits n (winner n)).card := by
    constructor
    · exact ⟨winner n-n,by rw [score_eq,canonical_score,sub_add_cancel]⟩
    · rintro x ⟨s,rfl⟩
      rw [score_eq,canonical_score]
      exact (hmax _).1
  rw [M.a,hg.csSup_eq]
  exact centered_score _ _ hlo hhi

#print axioms all_lengths_positive
#print axioms all_lengths_max

end OddMobility
