import OMAStatements.S_oeis_a208951

namespace OMA.S_oeis_a208951

open Set

private theorem point_inj {n} : Function.Injective (@point n) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp [point] at h₁ h₂
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

private theorem mem_lattice {n} {s : Set Plane} {p : Grid n} :
    p ∈ latticePoints n s ↔ point p ∈ s := by classical simp [latticePoints]

private theorem plot_mem {n} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    point (i, σ i) ∈ hull σ := subset_convexHull ℝ _ ⟨i,rfl⟩

private theorem unique_face {n} (σ : Equiv.Perm (Fin n)) (v : Grid n) (f : Plane → ℝ)
    (aff : ∀ (p q : Plane) (a b : ℝ), a+b=1 →
      f (a • p + b • q) = a * f p + b * f q)
    (zero : f (point v) = 0)
    (gen : ∀ i, (i, σ i) = v ∨ 0 < f (point (i, σ i)))
    {p : Grid n} (h : point p ∈ hull σ) (hp : f (point p) = 0) : p = v := by
  let T : Set Plane := {z | z = point v ∨ 0 < f z}
  have hT : Convex ℝ T := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy a b ha hb hab
    change _ = point v ∨ 0 < f _
    change x = point v ∨ 0 < f x at hx
    change y = point v ∨ 0 < f y at hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact Or.inl (Convex.combo_self hab _)
    · right; rw [aff _ _ _ _ hab, zero, mul_zero, zero_add]; positivity
    · right; rw [aff _ _ _ _ hab, zero, mul_zero, add_zero]; positivity
    · right; rw [aff _ _ _ _ hab]; positivity
  have incl : range (fun i => point (i, σ i)) ⊆ T := by
    rintro _ ⟨i,rfl⟩
    exact (gen i).imp (congrArg point) id
  rcases (convexHull_min incl hT h : point p = point v ∨ _) with e | pos
  · exact point_inj e
  · linarith

private abbrev Ix (k : ℕ) := Fin (k+4)
private def topI (k : ℕ) : Ix k := ⟨k+3, by omega⟩
private def inner (k : ℕ) : Finset (Grid (k+4)) :=
  (Finset.Ioo 0 (topI k)) ×ˢ (Finset.Ioo 0 (topI k))

private theorem inner_card (k : ℕ) : (inner k).card = (k+2)^2 := by
  simp [inner, Fin.card_Ioo, topI, pow_two]

private def contacts {k} (σ : Equiv.Perm (Ix k)) : Finset (Grid (k+4)) :=
  {(0,σ 0), (topI k,σ (topI k)), (σ.symm 0,0), (σ.symm (topI k),topI k)}

private theorem contacts_card {k} (σ : Equiv.Perm (Ix k)) : (contacts σ).card ≤ 4 := by
  unfold contacts
  apply le_trans (Finset.card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (Finset.card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (Finset.card_insert_le _ _)
  simp

private theorem outer_contacts {k} (σ : Equiv.Perm (Ix k)) :
    latticePoints _ (hull σ) ⊆ inner k ∪ contacts σ := by
  rintro ⟨x,y⟩ h
  have hh := mem_lattice.mp h
  have top_le (i : Ix k) : i ≤ topI k := by change i.val ≤ k+3; omega
  have pos {i : Ix k} (hi : i ≠ 0) : 0 < (i.val : ℝ) := by
    exact_mod_cast (show 0 < i.val by have := Fin.pos_iff_ne_zero.mpr hi; exact this)
  have subpos {i : Ix k} (hi : i ≠ topI k) : 0 < ((topI k).val : ℝ) - i.val := by
    apply sub_pos.mpr; exact_mod_cast (lt_of_le_of_ne (top_le i) hi : i < topI k)
  rw [Finset.mem_union]
  by_cases hx : x = 0
  · right; apply Finset.mem_insert.mpr; left
    apply unique_face σ _ Prod.fst (by intros; rfl) (by simp [point]) _ hh (by simp [point,hx])
    intro i; by_cases hi : i = 0
    · simp [hi]
    · exact Or.inr (pos hi)
  by_cases hx' : x = topI k
  · right; apply Finset.mem_insert_of_mem; apply Finset.mem_insert.mpr; left
    apply unique_face σ _ (fun z => (topI k).val - z.1) _ (by simp [point]) _ hh (by simp [point,hx'])
    · intro p q a b hab; simp; nlinarith [congrArg (fun r : ℝ => r*(topI k).val) hab]
    · intro i; by_cases hi : i = topI k
      · simp [hi]
      · exact Or.inr (subpos hi)
  by_cases hy : y = 0
  · right; apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem; apply Finset.mem_insert.mpr; left
    apply unique_face σ _ Prod.snd (by intros; rfl) (by simp [point]) _ hh (by simp [point,hy])
    intro i; by_cases hi : σ i = 0
    · left; rw [← hi, σ.symm_apply_apply]
    · exact Or.inr (pos hi)
  by_cases hy' : y = topI k
  · right; apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
    apply Finset.mem_singleton.mpr
    apply unique_face σ _ (fun z => (topI k).val - z.2) _ (by simp [point]) _ hh (by simp [point,hy'])
    · intro p q a b hab; simp; nlinarith [congrArg (fun r : ℝ => r*(topI k).val) hab]
    · intro i; by_cases hi : σ i = topI k
      · left; rw [← hi, σ.symm_apply_apply]
      · exact Or.inr (subpos hi)
  left
  exact Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨Fin.pos_iff_ne_zero.mpr hx,lt_of_le_of_ne (top_le x) hx'⟩,
    Finset.mem_Ioo.mpr ⟨Fin.pos_iff_ne_zero.mpr hy,lt_of_le_of_ne (top_le y) hy'⟩⟩

private theorem inside_inner {k} (σ : Equiv.Perm (Ix k)) :
    latticePoints _ (interior (hull σ)) ⊆ inner k := by
  let s := Set.Icc (0:ℝ) (k+3)
  have bounds (i : Ix k) : (i.val:ℝ) ∈ s := by
    constructor
    · positivity
    · exact_mod_cast (show i.val ≤ k+3 by omega)
  have sub : hull σ ⊆ s ×ˢ s := by
    apply convexHull_min _ ((convex_Icc _ _).prod (convex_Icc _ _))
    rintro _ ⟨i,rfl⟩; exact ⟨bounds i,bounds (σ i)⟩
  rintro ⟨x,y⟩ h
  have hi := interior_mono sub (mem_lattice.mp h)
  simp only [s,interior_prod_eq,interior_Icc] at hi
  obtain ⟨⟨a,b⟩,c,d⟩ := hi
  simp only [point] at a b c d
  apply Finset.mem_product.mpr
  constructor <;> apply Finset.mem_Ioo.mpr
  · change 0 < x.val ∧ x.val < k+3
    exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩
  · change 0 < y.val ∧ y.val < k+3
    exact ⟨by exact_mod_cast c,by exact_mod_cast d⟩

private theorem upper {k} (σ : Equiv.Perm (Ix k)) : twiceArea σ ≤ 2*(k+2)^2+2 := by
  classical
  have hi := Finset.card_le_card (inside_inner σ)
  have hc := (Finset.card_le_card (outer_contacts σ)).trans (Finset.card_union_le _ _)
  rw [inner_card] at hi hc
  have := contacts_card σ
  unfold twiceArea; split <;> omega

private theorem box_interior (t : ℝ) (ht : 1 ≤ t) {s : Set Plane} (hs : Convex ℝ s)
    (hA : ((0,1):Plane) ∈ s) (hB : ((1,t+1):Plane) ∈ s)
    (hD : ((t,0):Plane) ∈ s) (hC : ((t+1,t):Plane) ∈ s)
    {p : Plane} (hx : p.1 ∈ Icc 1 t) (hy : p.2 ∈ Icc 1 t) : p ∈ interior s := by
  let d := 1+t^2
  let u (z : Plane) := (z.1 + t*(z.2-1))/d
  let v (z : Plane) := (t*z.1 - (z.2-1))/d
  let o : Set Plane := u ⁻¹' Ioo 0 1 ∩ v ⁻¹' Ioo 0 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hopen : IsOpen o := by
    apply IsOpen.inter <;> apply IsOpen.preimage _ isOpen_Ioo <;> dsimp [u,v] <;> fun_prop
  have hin : p ∈ o := by
    obtain ⟨hx₁,hx₂⟩ := hx
    obtain ⟨hy₁,hy₂⟩ := hy
    change (0 < _ / d ∧ _ / d < 1) ∧ 0 < _ / d ∧ _ / d < 1
    simp only [lt_div_iff₀ hd,div_lt_iff₀ hd,zero_mul,one_mul,d]
    constructor <;> constructor <;> nlinarith [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hy₁),
      mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hy₂),
      mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hx₁),
      mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hx₂)]
  apply interior_maximal (t := o) _ hopen hin
  intro z hz
  change (0 < u z ∧ u z < 1) ∧ 0 < v z ∧ v z < 1 at hz
  have cmb {a b : Plane} (ha : a ∈ s) (hb : b ∈ s) {r : ℝ} (hr : 0 < r ∧ r < 1) :
      (1-r) • a + r • b ∈ s := hs ha hb (by linarith [hr.2]) hr.1.le (by ring)
  have H := cmb (cmb hA hB hz.1) (cmb hD hC hz.1) hz.2
  convert H using 1
  apply Prod.ext <;> simp [u,v,d] <;> field_simp [show (1 + t ^ 2) ≠ 0 from hd.ne'] <;> ring

private def oneI (k : ℕ) : Ix k := ⟨1,by omega⟩
private def penI (k : ℕ) : Ix k := ⟨k+2,by omega⟩
private def witness (k : ℕ) : Equiv.Perm (Ix k) :=
  ((Equiv.swap 0 (oneI k)).trans (Equiv.swap 0 (topI k))).trans (Equiv.swap 0 (penI k))

private theorem witness_values (k : ℕ) :
    witness k 0 = oneI k ∧ witness k (oneI k) = topI k ∧
    witness k (topI k) = penI k ∧ witness k (penI k) = 0 := by
  have ne₁ : oneI k ≠ 0 := by intro h; have := congrArg Fin.val h; simp [oneI] at this
  have ne₂ : topI k ≠ 0 := by intro h; have := congrArg Fin.val h; simp [topI] at this
  have ne₃ : penI k ≠ 0 := by intro h; have := congrArg Fin.val h; simp [penI] at this
  have ne₄ : oneI k ≠ topI k := by intro h; have := congrArg Fin.val h; simp [oneI,topI] at this
  have ne₅ : oneI k ≠ penI k := by intro h; have := congrArg Fin.val h; simp [oneI,penI] at this
  have ne₆ : topI k ≠ penI k := by intro h; have := congrArg Fin.val h; simp [topI,penI] at this
  simp [witness,Equiv.swap_apply_def,ne₁,ne₂,ne₃,ne₄,ne₅,ne₆, Ne.symm ne₄, Ne.symm ne₅, Ne.symm ne₆]

private theorem witness_contains (k : ℕ) :
    inner k ⊆ latticePoints _ (interior (hull (witness k))) := by
  obtain ⟨a,b,c,d⟩ := witness_values k
  have ha := plot_mem (witness k) 0
  have hb := plot_mem (witness k) (oneI k)
  have hc := plot_mem (witness k) (topI k)
  have hd := plot_mem (witness k) (penI k)
  rw [a] at ha; rw [b] at hb; rw [c] at hc; rw [d] at hd
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  apply mem_lattice.mpr
  apply box_interior (s := hull (witness k)) (k+2) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (convex_convexHull ℝ _)
  · simpa [point,oneI] using ha
  · convert hb using 1; simp [point,oneI,topI]; ring
  · simpa [point,penI] using hd
  · convert hc using 1; simp [point,penI,topI]; ring
  · obtain ⟨lo,hi⟩ := Finset.mem_Ioo.mp hx
    simp only [point]
    constructor
    · exact_mod_cast (show 1 ≤ x.val by change 0 < x.val at lo; omega)
    · exact_mod_cast (show x.val ≤ k+2 by change x.val < k+3 at hi; omega)
  · obtain ⟨lo,hi⟩ := Finset.mem_Ioo.mp hy
    simp only [point]
    constructor
    · exact_mod_cast (show 1 ≤ y.val by change 0 < y.val at lo; omega)
    · exact_mod_cast (show y.val ≤ k+2 by change y.val < k+3 at hi; omega)

private theorem inner_disjoint {k} (σ : Equiv.Perm (Ix k)) : Disjoint (inner k) (contacts σ) := by
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h₁
  obtain ⟨xa,xb⟩ := Finset.mem_Ioo.mp hx
  obtain ⟨ya,yb⟩ := Finset.mem_Ioo.mp hy
  simp only [contacts,Finset.mem_insert,Finset.mem_singleton] at h₂
  rcases h₂ with rfl | rfl | rfl | rfl <;> exact (lt_irrefl _ (by assumption))

private theorem contacts_mem {k} (σ : Equiv.Perm (Ix k)) :
    contacts σ ⊆ latticePoints _ (hull σ) := by
  intro p h
  simp only [contacts,Finset.mem_insert,Finset.mem_singleton] at h
  apply mem_lattice.mpr
  rcases h with rfl | rfl | rfl | rfl
  · exact plot_mem σ _
  · exact plot_mem σ _
  · simpa using plot_mem σ (σ.symm 0)
  · simpa using plot_mem σ (σ.symm (topI k))

private theorem four_contacts (k : ℕ) : (contacts (witness k)).card = 4 := by
  obtain ⟨a,b,c,d⟩ := witness_values k
  have b' := (witness k).symm_apply_eq.mpr b.symm
  have d' := (witness k).symm_apply_eq.mpr d.symm
  unfold contacts
  rw [a,c,b',d']
  simp [Finset.card_insert_of_notMem,oneI,penI,topI,Fin.ext_iff]

private theorem attain (k : ℕ) : twiceArea (witness k) = 2*(k+2)^2+2 := by
  classical
  apply le_antisymm (upper _)
  have inside := witness_contains k
  have hI := Finset.card_le_card inside
  have incl : inner k ∪ contacts (witness k) ⊆ latticePoints _ (hull (witness k)) := by
    apply Finset.union_subset _ (contacts_mem _)
    intro p hp
    exact mem_lattice.mpr (interior_subset (mem_lattice.mp (inside hp)))
  have hH := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint (inner_disjoint _),inner_card,four_contacts] at hH
  rw [inner_card] at hI
  have nonempty : interior (hull (witness k)) ≠ ∅ := by
    intro e
    rw [e] at hI
    simp [latticePoints] at hI
  rw [twiceArea,if_neg nonempty]; omega

theorem extremal (n : ℕ) (hn : 4 ≤ n) :
    IsGreatest (range (twiceArea (n := n))) (2*(n-2)^2+2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : k+4-2 = k+2 := by omega
  rw [e]; constructor
  · exact ⟨witness k, attain k⟩
  · rintro _ ⟨σ,rfl⟩; exact upper σ

end OMA.S_oeis_a208951

theorem OMA.solution : type_of% @OMA.S_oeis_a208951.main := OMA.S_oeis_a208951.extremal
