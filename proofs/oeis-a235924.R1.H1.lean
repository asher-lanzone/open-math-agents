import OMAReductions.R_oeis_a235924_R1

-- Credit: @asher-lanzone; @brennanmceachran identified the nine prime indices.
namespace A235924
open OMA.S_oeis_a235924

private def smallPrime (n : ℕ) :=
  if n ≤ 130 then decide n.Prime else Nat.gcd n 6466855489220473672507304395536485253155359447828049608975952322944781961185526165512707047229268452925683969240398027149120740074042105844737747799459310029635780991774612983803150965145600000000000000000000000000000000 == 1

private theorem small_spec {n : ℕ} (hn : n ≤ 16900) : smallPrime n = true ↔ n.Prime := by
  unfold smallPrime
  split_ifs with h
  · simp
  rw [show 6466855489220473672507304395536485253155359447828049608975952322944781961185526165512707047229268452925683969240398027149120740074042105844737747799459310029635780991774612983803150965145600000000000000000000000000000000 = Nat.factorial 130 by decide +kernel, beq_iff_eq]
  change n.Coprime (Nat.factorial 130) ↔ n.Prime
  constructor
  · intro hc
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hl := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
    nlinarith
  · exact fun hp => hp.coprime_factorial_of_lt (by omega)

private theorem indexedPrime {i v : ℕ} (hv : v ≤ 16900) (hp : v.Prime)
    (hc : (List.range v).countP smallPrime = i-1) : pr i = v := by
  have he : Nat.count Nat.Prime v = (List.range v).countP smallPrime := by
    unfold Nat.count
    apply List.countP_congr
    intro j hj
    have := List.mem_range.mp hj
    simpa only [decide_eq_true_eq] using (small_spec (n := j) (by omega)).symm
  rw [pr, ← hc, ← he, Nat.nth_count hp]

private def good (x : ℕ) : Prop :=
  x.Prime ∧ (pr x - x + 1).Prime ∧ (pr (pr x - x + 1) - (pr x - x + 1) + 1).Prime

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem good_17 : good 17 := by
  have h₁ : pr 17 = 59 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  have h₂ : pr 43 = 191 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  unfold good
  rw [h₁, show 59 - 17 + 1 = 43 by decide, h₂]
  norm_num

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem good_23 : good 23 := by
  have h₁ : pr 23 = 83 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  have h₂ : pr 61 = 283 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  unfold good
  rw [h₁, show 83 - 23 + 1 = 61 by decide, h₂]
  norm_num

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem good_41 : good 41 := by
  have h₁ : pr 41 = 179 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  have h₂ : pr 139 = 797 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  unfold good
  rw [h₁, show 179 - 41 + 1 = 139 by decide, h₂]
  norm_num

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem good_61 : good 61 := by
  have h₁ : pr 61 = 283 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  have h₂ : pr 223 = 1409 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  unfold good
  rw [h₁, show 283 - 61 + 1 = 223 by decide, h₂]
  norm_num

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem good_83 : good 83 := by
  have h₁ : pr 83 = 431 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  have h₂ : pr 349 = 2351 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  unfold good
  rw [h₁, show 431 - 83 + 1 = 349 by decide, h₂]
  norm_num

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem good_181 : good 181 := by
  have h₁ : pr 181 = 1087 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  have h₂ : pr 907 = 7057 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  unfold good
  rw [h₁, show 1087 - 181 + 1 = 907 by decide, h₂]
  norm_num

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem good_271 : good 271 := by
  have h₁ : pr 271 = 1741 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  have h₂ : pr 1471 = 12301 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  unfold good
  rw [h₁, show 1741 - 271 + 1 = 1471 by decide, h₂]
  norm_num

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem good_311 : good 311 := by
  have h₁ : pr 311 = 2063 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  have h₂ : pr 1753 = 14969 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  unfold good
  rw [h₁, show 2063 - 311 + 1 = 1753 by decide, h₂]
  norm_num

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem good_337 : good 337 := by
  have h₁ : pr 337 = 2269 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  have h₂ : pr 1933 = 16703 := indexedPrime (by decide) (by norm_num) (by decide +kernel)
  unfold good
  rw [h₁, show 2269 - 337 + 1 = 1933 by decide, h₂]
  norm_num


private def witness (i : ℕ) := (#[
    7, 13, 9, 13, 5, 25, 13, 8, 3, 4, 11, 6, 15, 16, 3, 4, 15, 6, 28, 21, 15, 20, 15, 16,
    5, 21, 28, 8, 38, 10, 5, 7, 28, 8, 16, 10, 9, 12, 14, 59, 36, 5, 18, 5, 8, 6, 8, 15,
    10, 15, 12, 3, 4, 10, 6, 15, 16, 58, 24, 4, 20, 15, 16, 3, 4, 4, 6, 15, 16, 34, 24, 64,
    20, 7, 7, 5, 24, 58, 8, 8, 10, 5, 12, 9, 8, 18, 10, 3, 12, 3, 4, 34, 6, 5, 33, 60,
    8, 16, 10, 7, 12, 9, 35, 8, 13, 10, 14, 12, 68, 7, 18, 9, 21, 7, 17, 9, 14, 26, 52, 3,
    4, 48, 6, 27, 18, 7, 52, 9, 44, 5, 15, 16, 8, 42, 10, 20, 12, 7, 5, 9, 32, 8, 32, 10,
    14, 12, 32, 13, 18, 7, 40, 3, 4, 35, 6, 21, 14, 39, 48, 8, 18, 10, 28, 3, 4, 35, 6, 43,
    60, 17, 36, 13, 15, 16, 56, 7, 20, 9, 34, 7, 24, 9, 14, 36, 26, 5, 14, 30, 8, 12, 18, 75,
    12, 33, 24, 17, 78, 34, 50, 29, 30, 15, 16, 34, 44, 72, 20, 17, 78, 28, 24, 39, 34, 17, 66, 15,
    16, 45, 34, 12, 20, 37, 32, 18, 24, 45, 48, 37, 32, 29, 30, 17, 48, 5, 92, 12, 8, 15, 10, 33,
    12, 21, 20, 27, 48, 94, 24, 17, 28, 17, 60, 29, 30, 57, 40, 6, 36, 15, 16, 63, 13, 26, 20, 28,
    32, 15, 16, 13, 21, 13, 20, 13, 30, 25, 24, 11, 66, 21, 48, 13, 30, 33, 26, 15, 16, 98, 22, 21,
    20, 15, 16, 5, 24, 15, 8, 7, 10, 9, 12, 330, 24, 17, 14, 26, 30, 28, 18, 51, 30, 5, 114, 5,
    8, 15, 10, 15, 12, 22, 20, 42, 20, 35, 24, 249, 24, 39, 58, 29, 30, 358, 30, 45, 48, 47, 3, 4,
    66, 15, 16, 13, 108, 157, 20, 39, 60, 5, 24, 21, 8, 45, 10, 29, 12, 21, 28, 13, 44, 38, 26, 5,
    28, 33, 8, 21, 10, 169, 12, 15, 16, 19, 28, 43, 20, 5, 42, 35, 24, 17, 10, 39, 12, 17, 30, 25,
    42, 45, 38, 47, 84, 22, 67, 33, 52, 17, 66, 4, 32, 15, 16, 149, 8, 43, 20, 23, 12, 21, 24, 13,
    32, 11, 34, 29, 30, 13, 86, 21, 40, 149, 78, 13, 26, 21, 28, 15, 48, 292, 26, 21, 28, 9, 36, 13,
    26, 6, 28, 142, 36, 25, 18, 21, 58, 370, 36, 13, 26, 33, 28, 3, 42, 25, 6, 15, 16, 3, 36, 7,
    20, 5, 28, 201, 8, 3, 10, 6, 12, 27, 18, 11, 44, 74, 109, 76, 42, 49, 50, 184, 38, 29, 66, 13,
    37, 170, 93, 5, 171, 188, 8, 21, 10, 5, 12, 4, 8, 6, 10, 315, 12, 226, 62, 14, 41, 19, 36, 18,
    105, 11, 58, 109, 42, 27, 86, 112, 316, 124, 25, 13, 22, 74, 430, 76, 38, 13, 98, 21, 73, 177, 13, 168,
    26, 21, 28, 133, 171, 44, 26, 100, 28, 3, 36, 3, 4, 19, 6, 23, 36, 13, 69, 26, 73, 27, 42, 101,
    125, 21, 39, 5, 55, 19, 8, 100, 10, 66, 12, 19, 57, 27, 46, 52, 36, 92, 63, 27, 61, 224, 42, 3,
    4, 34, 6, 23, 165, 3, 4, 40, 6, 3, 4, 72, 6, 88, 5, 48, 54, 19, 53, 10, 284, 12, 54, 84,
    226, 27, 46, 60, 93, 13, 232, 89, 304, 150, 13, 110, 38, 21, 236, 3, 4, 196, 26, 201, 28, 11, 214, 26,
    38, 26, 242, 11, 36, 124, 65, 115, 22, 36, 42, 36, 41, 101, 22, 11, 54, 42, 41, 518, 248, 189, 117, 106,
    65, 306, 22, 150, 202, 19, 322, 79, 37, 11, 474, 125, 202, 27, 268, 104, 37, 3, 4, 201, 6, 104, 75, 112,
    38, 101, 61, 11, 57, 82, 29, 101, 298, 152, 51, 82, 57, 192, 22, 73, 54, 88, 63, 186, 256, 74, 147, 19,
    178, 3, 4, 68, 6, 19, 25, 3, 4, 91, 6, 58, 35, 3, 4, 80, 6, 101, 38, 156, 61, 147, 27, 109,
    38, 44, 266, 140, 438, 52, 17, 50, 322, 11, 54, 83, 77, 102, 158, 3, 4, 109, 6, 156, 22, 32, 172, 34,
    402, 54, 230, 61, 93, 40, 196, 66, 322, 126, 99, 59, 320, 3, 4, 122, 6, 19, 148, 77, 244, 16, 21, 123,
    5, 27, 268, 11, 5, 10, 202, 8, 37, 10, 438, 12, 38, 36, 22, 11, 202, 99, 220, 42, 128, 214, 504, 53,
    276, 201, 22, 87, 54, 133, 178, 171, 244, 81, 63, 62, 184, 189, 226, 101, 122, 154, 124, 108, 232, 74, 118, 76,
    107, 114, 37, 125, 160, 19, 236, 3, 4, 125, 6, 109, 218, 27, 170, 125, 250, 97, 218, 171, 222, 61, 57, 147,
    38, 186, 228, 119, 63, 41, 218, 41, 25, 69, 230, 129, 192, 77, 37, 69, 54, 76, 378, 55, 104, 55, 104, 105,
    5, 3, 4, 8, 6, 10, 112, 12, 92, 50, 57, 77, 266, 61, 13, 75, 63, 75, 162, 110, 198, 57, 21, 162,
    82, 3, 4, 26, 6, 28, 88, 3, 4, 63, 6, 53, 106, 36, 25, 239, 76, 29, 100, 29, 74, 93, 33, 53,
    156, 122, 110, 99, 110, 199, 64, 177, 122, 44, 68, 93, 136, 108, 168, 50, 348, 99, 154, 114, 208, 405, 58, 131,
    58, 131, 122, 162, 104, 97, 108, 66, 37, 125, 414, 54, 112, 41, 96, 25, 106, 660, 124, 3, 4, 254, 6, 33,
    126, 37, 25
  ] : Array ℕ)[i]?.getD 0

private def phi (n : ℕ) := (List.range n).countP fun i => decide (n.Coprime i)

private theorem phi_eq (n : ℕ) : phi n = Nat.totient n :=
  Nat.count_eq_card_filter_range (n.Coprime ·) n

private def condition (i : ℕ) :=
  let n := i+38
  let k := witness i
  decide (0 < k ∧ k < n ∧ 3 ∣ phi (n-k) ∧ phi k + phi (n-k)/3 + 1 ∈ ([17, 23, 41, 61, 83, 181, 271, 311, 337] : List ℕ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked : (List.range 963).all condition = true := by decide +kernel

theorem finish : OMA.R_oeis_a235924_R1.H1 := by
  intro n hlo hhi
  let i := n-38
  have hi : i < 963 := by dsimp [i]; omega
  have he : i+38 = n := by dsimp [i]; omega
  have h : condition i = true := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  simp only [condition, he, phi_eq, decide_eq_true_eq] at h
  obtain ⟨hpos, hlt, hdiv, hmem⟩ := h
  have hg : good (p n (witness i)) := by
    change p n (witness i) ∈ ([17, 23, 41, 61, 83, 181, 271, 311, 337] : List ℕ) at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h <;> rw [h] <;> first | exact good_17 | exact good_23 | exact good_41 | exact good_61 | exact good_83 | exact good_181 | exact good_271 | exact good_311 | exact good_337
  have hf : {k : ℕ | P n k}.Finite :=
    (Set.finite_lt_nat n).subset fun k hk => hk.2.1
  exact (Set.ncard_pos hf).mpr ⟨witness i, hpos, hlt, hdiv, hg⟩

end A235924

theorem OMA.solution : OMA.R_oeis_a235924_R1.H1 := A235924.finish
