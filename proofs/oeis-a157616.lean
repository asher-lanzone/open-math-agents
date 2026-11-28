import OMAStatements.S_oeis_a157616

namespace OMA.S_oeis_a157616

private theorem two_steps (p : Path n l) (t : ℕ) (ht : t+2 < l) :
    (p.atTime (t+2)).1%2 + (p.atTime t).1%2 = 1 ∧
    (p.atTime (t+2)).2%2 + (p.atTime t).2%2 = 1 := by
  have a := p.step t (by omega)
  have b := p.step (t+1) ht
  rw [show t+1+1 = t+2 by omega] at b
  simp only [H, V, Neighbor] at a b
  split at a <;> split at b <;> omega

private theorem odd_upper_bound (p : Path (2*k+1) l) (start : Corner (2*k+1) (p.atTime 0)) :
    l ≤ 4*(k*k)+2 := by
  by_contra! long
  have evenTime (i : ℕ) (ht : 4*i < l) :
      (p.atTime (4*i)).1%2 = 0 ∧ (p.atTime (4*i)).2%2 = 0 := by
    induction i with
    | zero =>
      obtain ⟨a,b⟩ := start
      simp only [Nat.mul_zero]
      omega
    | succ i ih =>
      have a := ih (by omega)
      have b := two_steps p (4*i) (by omega)
      have c := two_steps p (4*i+2) (by omega)
      rw [show 4*(i+1) = (4*i+2)+2 by omega]
      omega
  let t (i : Fin (k*k+1)) := 4*i.val+2
  have ht (i : Fin (k*k+1)) : t i < l := by dsimp [t]; have := i.isLt; omega
  have oddTime (i : Fin (k*k+1)) :
      (p.atTime (t i)).1%2 = 1 ∧ (p.atTime (t i)).2%2 = 1 := by
    have hi := ht i
    dsimp [t] at *
    have := evenTime i (by omega)
    have := two_steps p (4*i) hi
    omega
  let code (i : Fin (k*k+1)) : Fin k × Fin k :=
    (⟨(p.atTime (t i)).1/2, by have := (p.bound _ (ht i)).1; have := (oddTime i).1; omega⟩,
     ⟨(p.atTime (t i)).2/2, by have := (p.bound _ (ht i)).2; have := (oddTime i).2; omega⟩)
  have inj : Function.Injective code := by
    intro i j h
    have a := congrArg (fun s : Fin k × Fin k => s.1.val) h
    have b := congrArg (fun s : Fin k × Fin k => s.2.val) h
    dsimp [code] at a b
    have := oddTime i
    have := oddTime j
    have e := p.unique _ (ht i) _ (ht j) (Prod.ext (by omega) (by omega))
    apply Fin.ext
    dsimp [t] at e
    omega
  have := Fintype.card_le_of_injective code inj
  simp at this

private structure Packing (k m : ℕ) where
  row : Fin m → ℕ
  left : Fin m → ℕ
  rowLt : ∀ i, row i < 2*k
  leftLt : ∀ i, left i + 1 < 2*k
  separate : ∀ i j, i ≠ j → row i = row j →
    left i + 1 < left j ∨ left j + 1 < left i

private theorem full_strip {k m : ℕ} (d : Packing k m) (hk : 0 < k)
    (hm : k*(2*k-1) < m) :
    ∃ r < k, ∀ y, y/2 = r → ∀ j < k, ∃ i, d.row i = y ∧ d.left i = 2*j := by
  classical
  let band (i : Fin m) : Fin k := ⟨d.row i/2, by have := d.rowLt i; omega⟩
  obtain ⟨r,hr⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card band (by simpa using hm)
  let S := Finset.univ.filter (fun i => band i = r)
  change 2*k-1 < S.card at hr
  let slot (i : S) : Fin 2 × Fin k :=
    (⟨d.row i % 2, by omega⟩, ⟨d.left i/2, by have := d.leftLt i; omega⟩)
  have bandEq (i : S) : d.row i/2 = r := by
    have hi := (Finset.mem_filter.mp i.property).2
    exact congrArg Fin.val hi
  have hi : Function.Injective slot := by
    intro i j h
    have er := congrArg (fun s : Fin 2 × Fin k => s.1.val) h
    have ec := congrArg (fun s : Fin 2 × Fin k => s.2.val) h
    dsimp [slot] at er ec
    apply Subtype.ext
    by_contra hn
    have := d.separate _ _ hn (by have := bandEq i; have := bandEq j; omega)
    omega
  have hs : Function.Surjective slot := by
    apply ((Fintype.bijective_iff_injective_and_card slot).2 ⟨hi, ?_⟩).2
    have := Fintype.card_le_of_injective slot hi
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at *
    omega
  refine ⟨r, r.isLt, ?_⟩
  intro y hy
  have cover (j : ℕ) (hj : j < k) : ∃ i, d.row i = y ∧ d.left i/2 = j := by
    obtain ⟨i,h⟩ := hs (⟨y%2, by omega⟩, ⟨j,hj⟩)
    have a := congrArg (fun s : Fin 2 × Fin k => s.1.val) h
    have b := congrArg (fun s : Fin 2 × Fin k => s.2.val) h
    dsimp [slot] at a b
    exact ⟨i, by have := bandEq i; omega, b⟩
  have force (z : ℕ) : ∀ j < k, k-1-j = z → ∃ i, d.row i = y ∧ d.left i = 2*j := by
    induction z with
    | zero =>
      intro j hj h
      obtain ⟨i,a,b⟩ := cover j hj
      exact ⟨i,a,by have := d.leftLt i; omega⟩
    | succ z ih =>
      intro j hj h
      obtain ⟨a,ar,ac⟩ := cover j hj
      obtain ⟨b,br,bc⟩ := ih (j+1) (by omega) (by omega)
      have ne : a ≠ b := by intro e; subst b; omega
      have := d.separate a b ne (ar.trans br.symm)
      exact ⟨a,ar,by omega⟩
  exact fun j hj => force _ j hj rfl

private theorem horizontal_strip (p : Path (2*k) l) (idx : Cell → ℕ)
    (idx_at : ∀ t < l, idx (p.atTime t) = t) (hk : 0 < k)
    (hm : k*(2*k-1) < (l-1)/2) :
    ∃ r < k, ∀ y, y/2 = r → ∀ j < k, Neighbor (idx (2*j,y)) (idx (2*j+1,y)) ∧
      p.atTime (idx (2*j,y)) = (2*j,y) ∧ p.atTime (idx (2*j+1,y)) = (2*j+1,y) := by
  let m := (l-1)/2
  let s (i : Fin m) := 2*i.val + p.phase%2
  have ht (i : Fin m) : s i + 1 < l := by
    have h := i.isLt; dsimp [m] at h; dsimp [s]; omega
  have he (i : Fin m) : H (p.atTime (s i)) (p.atTime (s i + 1)) := by
    have h := p.step _ (ht i)
    simpa only [if_pos (show (s i + p.phase)%2 = 0 by dsimp [s]; omega)] using h
  let f (i : Fin m) := (p.atTime (s i)).1 + 1 = (p.atTime (s i+1)).1
  let a (i : Fin m) := if f i then s i else s i + 1
  let b (i : Fin m) := if f i then s i + 1 else s i
  have ai i : s i ≤ a i ∧ a i ≤ s i+1 := by dsimp [a]; split <;> omega
  have bi i : s i ≤ b i ∧ b i ≤ s i+1 := by dsimp [b]; split <;> omega
  have ax i : (p.atTime (a i)).1 + 1 = (p.atTime (b i)).1 := by
    have := (he i).1; dsimp [Neighbor] at this
    dsimp [a,b,f]; split <;> omega
  have ay i : (p.atTime (a i)).2 = (p.atTime (b i)).2 := by
    have := (he i).2; dsimp [a,b]; split <;> omega
  have ne i : Neighbor (a i) (b i) := by dsimp [a,b,Neighbor]; split <;> omega
  let row (i : Fin m) := (p.atTime (a i)).2
  let left (i : Fin m) := (p.atTime (a i)).1
  have separate i j (hn : i ≠ j) (hr : row i = row j) :
      left i + 1 < left j ∨ left j + 1 < left i := by
    have disj (u v : ℕ) (hu : s i ≤ u ∧ u ≤ s i+1) (hv : s j ≤ v ∧ v ≤ s j+1)
        (hy : (p.atTime u).2 = (p.atTime v).2) : (p.atTime u).1 ≠ (p.atTime v).1 := by
      intro hx
      have e := p.unique _ (by have := ht i; omega) _ (by have := ht j; omega) (Prod.ext hx hy)
      apply hn; apply Fin.ext; dsimp [s] at hu hv; omega
    dsimp [row] at hr
    have := disj _ _ (ai i) (ai j) hr
    have := disj _ _ (ai i) (bi j) (hr.trans (ay j))
    have := disj _ _ (bi i) (ai j) ((ay i).symm.trans hr)
    have := ax i; have := ax j
    dsimp [left]; omega
  let d : Packing k m := ⟨row, left, fun i => (p.bound _ (by have := ai i; have := ht i; omega)).2,
    fun i => by
      have hx := (p.bound (b i) (by have := bi i; have := ht i; omega)).1
      dsimp [left]; have := ax i; omega,
    separate⟩
  obtain ⟨r,hr,h⟩ := full_strip d hk hm
  refine ⟨r,hr,?_⟩
  intro y hy j hj
  obtain ⟨i,hy',hx⟩ := h _ hy _ hj
  change (p.atTime (a i)).1 = 2*j at hx
  change (p.atTime (a i)).2 = y at hy'
  have ha : p.atTime (a i) = (2*j,y) := Prod.ext hx hy'
  have hb : p.atTime (b i) = (2*j+1,y) := Prod.ext (by change _ = 2*j+1; rw [← ax i,hx]) ((ay i).symm.trans hy')
  rw [← ha, ← hb, idx_at _ (by have := ht i; have := ai i; omega),
    idx_at _ (by have := ht i; have := bi i; omega)]
  exact ⟨ne i,rfl,rfl⟩

private def Path.swap (p : Path n l) : Path n l where
  atTime t := (p.atTime t).swap
  bound t ht := ⟨(p.bound t ht).2,(p.bound t ht).1⟩
  unique i hi j hj e := p.unique i hi j hj (by simpa using congrArg Prod.swap e)
  phase := p.phase+1
  step t ht := by
    have e := p.step t ht
    split at e <;> split <;> first | exact e | omega

theorem even_upper_bound (hk : 0 < k) (p : Path (2*k) l) :
    l ≤ 4*(k*k)-2*k+2 := by
  classical
  by_contra! tooLong
  have ar : k*(2*k-1)+k = 2*(k*k) := calc
    _ = k*((2*k-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
    _ = _ := by rw [show 2*k-1+1 = 2*k by omega]; ac_rfl
  have hm : k*(2*k-1) < (l-1)/2 := by omega
  let idx (v : Cell) := if h : ∃ t, t < l ∧ p.atTime t = v then Nat.find h else 0
  have idx_at t (ht : t < l) : idx (p.atTime t) = t := by
    have e : ∃ s, s < l ∧ p.atTime s = p.atTime t := ⟨t,ht,rfl⟩
    simp only [idx,dif_pos e]
    exact p.unique _ (Nat.find_spec e).1 _ ht (Nat.find_spec e).2
  obtain ⟨r,hr,h⟩ := horizontal_strip p idx idx_at hk hm
  obtain ⟨c,hc,v⟩ := horizontal_strip p.swap (fun z => idx z.swap)
    (by intro t ht; exact idx_at t ht) hk hm
  have a := h (2*r) (by omega) c hc
  have b := h (2*r+1) (by omega) c hc
  have d := (v (2*c) (by omega) r hr).1
  have e := (v (2*c+1) (by omega) r hr).1
  dsimp [Prod.swap] at d e
  have d1 : idx (2*c,2*r) ≠ idx (2*c+1,2*r+1) := by
    intro u; have w := a.2.1.symm.trans ((congrArg p.atTime u).trans b.2.2)
    have := congrArg Prod.fst w; simp at this
  have d2 : idx (2*c+1,2*r) ≠ idx (2*c,2*r+1) := by
    intro u; have w := a.2.2.symm.trans ((congrArg p.atTime u).trans b.2.1)
    have := congrArg Prod.fst w; simp at this
  have t := a.1; have u := b.1
  dsimp [Neighbor] at t u d e
  omega


end OMA.S_oeis_a157616


namespace OMA.S_oeis_a157616
namespace Odd

private def pre (t : ℕ) : Cell := if t = 0 then (0,0) else (1,0)

private def block (k r j s : ℕ) : Cell :=
  let u := if s = 0 then 2*j+1 else if s = 3 then (if j+1=k then 2*j+1 else 2*j+3) else 2*j+2
  let x := if r%2 = 0 then u else 2*k-u
  let y := if s < 2 then 2*r+1 else if j+1=k then 2*r+2 else 2*r
  (x,y)

private def tag (p : Cell) : ℕ :=
  if p.2%2=1 then (if p.1%2=1 then 0 else 1) else (if p.1%2=0 then 2 else 3)

private theorem color (hj : j < k) (hs : s < 4) : tag (block k r j s) = s := by
  interval_cases s <;> simp [tag,block] <;> split_ifs <;> omega

private theorem inj (hj : j < k) (hb : b < k) (hs : s < 4) (ht : t < 4)
    (h : block k r j s = block k a b t) : r = a ∧ j = b ∧ s = t := by
  have hst : s = t := (color (r:=r) hj hs).symm.trans ((congrArg tag h).trans (color hb ht))
  subst t
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  interval_cases s <;> simp [block] at x y <;> split_ifs at x y <;> omega

private theorem disjoint (hj : j < k) (hs : s < 4) (ht : t < 2) :
    pre t ≠ block k r j s := by
  intro h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  interval_cases t <;> interval_cases s <;> simp [pre,block] at x y <;> split_ifs at * <;> omega

private theorem bounded (hr : r < k) (hj : j < k) (hs : s < 4) :
    (block k r j s).1 < 2*k+1 ∧ (block k r j s).2 < 2*k+1 := by
  interval_cases s <;> simp [block] <;> split_ifs <;> omega

private theorem inside (hj : j < k) (hs : s < 3) :
    if s%2=0 then H (block k r j s) (block k r j (s+1))
    else V (block k r j s) (block k r j (s+1)) := by
  interval_cases s <;> simp [block,H,V,Neighbor] <;> (try split_ifs) <;> omega

private theorem next_col (hj : j+1 < k) :
    V (block k r j 3) (block k r (j+1) 0) := by
  simp [block,V,Neighbor]; split_ifs <;> omega

private theorem next_row (hj : j+1 = k) :
    V (block k r j 3) (block k (r+1) 0 0) := by
  simp [block,V,Neighbor]; split_ifs <;> omega

private def tail (k z : ℕ) := block k (z/4/k) (z/4%k) (z%4)

private theorem tail_inj (hk : 0 < k) (h : tail k z = tail k w) : z = w := by
  obtain ⟨r,j,s⟩ := inj (Nat.mod_lt _ hk) (Nat.mod_lt _ hk)
    (Nat.mod_lt _ (by decide : 0 < 4)) (Nat.mod_lt _ (by decide : 0 < 4)) h
  have u := Nat.div_add_mod (z/4) k
  have v := Nat.div_add_mod (w/4) k
  rw [r,j] at u
  omega

private theorem tail_step (hk : 0 < k) :
    if z%2=0 then H (tail k z) (tail k (z+1)) else V (tail k z) (tail k (z+1)) := by
  dsimp [tail]
  by_cases endBlock : z%4=3
  · rw [if_neg (by omega), endBlock, show (z+1)%4 = 0 by omega,
      show (z+1)/4 = z/4+1 by omega]
    let u := z/4
    change V (block k (u/k) (u%k) 3) (block k ((u+1)/k) ((u+1)%k) 0)
    have h := Nat.div_add_mod u k
    have hh := Nat.mod_lt u hk
    by_cases e : u%k+1 = k
    · have eq : u+1 = k*(u/k+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      rw [eq, Nat.mul_div_cancel_left _ hk, Nat.mul_mod_right]
      exact next_row e
    · have eq : u+1 = k*(u/k)+(u%k+1) := by omega
      have less : u%k+1 < k := by omega
      rw [eq, Nat.mul_add_div hk, Nat.mul_add_mod, Nat.div_eq_of_lt less,
        Nat.mod_eq_of_lt less, Nat.add_zero]
      exact next_col less
  · have h := inside (r:=z/4/k) (Nat.mod_lt (z/4) hk) (s:=z%4) (by omega)
    rw [show (z+1)/4 = z/4 by omega, show (z+1)%4 = z%4+1 by omega]
    simpa only [show z%4%2 = z%2 by omega] using h

private def atT (k t : ℕ) := if t<2 then pre t else tail k (t-2)

def make (hk : 0 < k) : Path (2*k+1) (4*(k*k)+2) where
  atTime := atT k
  phase := 0
  bound t ht := by
    dsimp [atT]; split
    · next h => interval_cases t <;> simp [pre]; omega
    · exact bounded ((Nat.div_lt_iff_lt_mul hk).2 (by omega)) (Nat.mod_lt _ hk) (by omega)
  unique i hi j hj h := by
    dsimp [atT] at h
    split at h <;> split at h
    · next a b => interval_cases i <;> interval_cases j <;> simp_all [pre]
    · exact (disjoint (Nat.mod_lt _ hk) (by dsimp [tail] at h; omega) (by omega) h).elim
    · exact (disjoint (Nat.mod_lt _ hk) (by dsimp [tail] at h; omega) (by omega) h.symm).elim
    · have := tail_inj hk h; omega
  step t ht := by
    by_cases h : t < 1
    · interval_cases t; simp [atT,pre,H,Neighbor]
    by_cases h' : t = 1
    · subst t
      simp [atT,pre,tail,block,V,Neighbor]
    · have h1 : ¬t<2 := by omega
      have h2 : ¬t+1<2 := by omega
      simp only [atT,if_neg h1,if_neg h2,show t+1-2 = t-2+1 by omega,
        show (t+0)%2 = (t-2)%2 by omega]
      exact tail_step hk

theorem starts (hk : 0 < k) : (make hk).atTime 0 = (0,0) := rfl

end Odd
end OMA.S_oeis_a157616


namespace OMA.S_oeis_a157616
namespace Even

private def frame (n t : ℕ) : Cell :=
  if t < 2*n+2 then (n+1-t/2, ((t+1)/2)%2)
  else let s := t-(2*n+2); (s/2%2,1+(s+1)/2)

private theorem frame_box (hn : 2 ≤ n) (ht : t < 4*n+2) :
    (frame n t).1 < n+2 ∧ (frame n t).2 < n+2 ∧
    ((frame n t).1 < 2 ∨ (frame n t).2 < 2) := by
  unfold frame; split <;> dsimp <;> omega

private theorem frame_unique (hn : n%2 = 0) (_hi : i < 4*n+2) (_hj : j < 4*n+2)
    (h : frame n i = frame n j) : i = j := by
  unfold frame at h; split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem frame_step (hn : n%2 = 0) (_ht : t+1 < 4*n+2) :
    if (t+1)%2 = 0 then H (frame n t) (frame n (t+1)) else V (frame n t) (frame n (t+1)) := by
  simp only [H,V,Neighbor,frame]; split_ifs <;> dsimp <;> omega

private def rotate (n : ℕ) (a : Cell) : Cell := (n+1-a.1,n+1-a.2)

private theorem rotH {a b : Cell} (ha : a.1<n ∧ a.2<n) (hb : b.1<n ∧ b.2<n) (h : H a b) :
    H (rotate n a) (rotate n b) := by dsimp [H,Neighbor,rotate] at *; omega

private theorem rotV {a b : Cell} (ha : a.1<n ∧ a.2<n) (hb : b.1<n ∧ b.2<n) (h : V a b) :
    V (rotate n a) (rotate n b) := by dsimp [V,Neighbor,rotate] at *; omega

private def extendAt (p : Path n l) (t : ℕ) : Cell :=
  if t < 4*n+2 then frame n t else rotate n (p.atTime (t-(4*n+2)))

private def Good (n l : ℕ) :=
  ∃ p : Path n l, p.phase = 1 ∧ p.atTime 0 = (n-1,0)

private theorem extend (hn : 2 ≤ n) (hp : n%2=0) (g : Good n l) :
    Good (n+2) (l+(4*n+2)) := by
  obtain ⟨p,phase,start⟩ := g
  let q : Path (n+2) (l+(4*n+2)) := {
    atTime := extendAt p
    phase := 1
    bound := by
      intro t ht
      unfold extendAt; split
      · next hf => exact ⟨(frame_box hn hf).1,(frame_box hn hf).2.1⟩
      · dsimp [rotate]; omega
    unique := by
      intro i hi j hj h
      unfold extendAt at h
      split at h <;> split at h
      · exact frame_unique hp (by omega) (by omega) h
      · next a b =>
          have := (frame_box hn a).2.2
          have := p.bound (j-(4*n+2)) (by omega)
          rw [h] at *; dsimp [rotate] at *; omega
      · next a b =>
          have := (frame_box hn b).2.2
          have := p.bound (i-(4*n+2)) (by omega)
          rw [← h] at *; dsimp [rotate] at *; omega
      · have ai := p.bound (i-(4*n+2)) (by omega)
        have bj := p.bound (j-(4*n+2)) (by omega)
        simp only [rotate,Prod.mk.injEq] at h
        have := p.unique _ (by omega) _ (by omega)
          (show p.atTime (i-(4*n+2)) = p.atTime (j-(4*n+2)) from Prod.ext (by omega) (by omega))
        omega
    step := by
      intro t ht
      unfold extendAt
      by_cases h : t+1 < 4*n+2
      · rw [if_pos h,if_pos (by omega : t < 4*n+2)]
        exact frame_step hp h
      by_cases h' : t < 4*n+2
      · rw [if_pos h',if_neg h,show t+1-(4*n+2)=0 by omega,start,
          if_pos (by omega : (t+1)%2=0)]
        simp only [H,Neighbor,frame,rotate,if_neg (by omega : ¬t<2*n+2)]
        dsimp; omega
      · rw [if_neg h',if_neg h,show t+1-(4*n+2)=t-(4*n+2)+1 by omega]
        have hb := p.bound (t-(4*n+2)) (by omega)
        have hc := p.bound (t-(4*n+2)+1) (by omega)
        have he := p.step (t-(4*n+2)) (by omega)
        rw [phase,show (t-(4*n+2)+1)%2=(t+1)%2 by omega] at he
        split at he <;> split <;> first | exact rotH hb hc he | exact rotV hb hc he | omega
  }
  refine ⟨q,rfl,?_⟩
  change extendAt p 0 = _
  simp [extendAt,frame]

private theorem two : Good 2 4 := by
  let xy (t : ℕ) : Cell := if t=0 then (1,0) else if t=1 then (1,1) else if t=2 then (0,1) else (0,0)
  let p : Path 2 4 := {
    atTime := xy
    phase := 1
    bound := by intro t ht; interval_cases t <;> decide
    unique := by intro i hi j hj h; interval_cases i <;> interval_cases j <;> simp_all [xy]
    step := by
      intro t ht
      have : t<3 := by omega
      interval_cases t <;> simp [H,V,Neighbor,xy]
  }
  exact ⟨p,rfl,rfl⟩

private theorem all (k : ℕ) : Good (2*k+2) (4*(k*k)+6*k+4) := by
  induction k with
  | zero => exact two
  | succ k ih =>
    have := extend (by omega : 2 ≤ 2*k+2) (by omega) ih
    convert this using 1 <;> ring

theorem make (hk : 0 < k) : Attainable (2*k) (4*(k*k)-2*k+2) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have h := all j
  have hn : 2*j+2 = 2*(j+1) := by omega
  have hl : 4*((j+1)*(j+1)) = (4*(j*j)+6*j+4)+2*(j+1)-2 := by
    rw [show 4*(j*j)+6*j+4+2*(j+1) = 4*((j+1)*(j+1))+2 by ring]; omega
  rw [hn,show 4*(j*j)+6*j+4 = 4*((j+1)*(j+1))-2*(j+1)+2 by omega] at h
  obtain ⟨p, _, start⟩ := h
  exact ⟨p, by omega, by rw [start]; exact ⟨Or.inr rfl, Or.inl rfl⟩⟩

end Even
end OMA.S_oeis_a157616

namespace OMA.S_oeis_a157616

private theorem single : IsGreatest {l : ℕ | Attainable 1 l} 1 := by
  constructor
  · exact ⟨{
      atTime := fun _ => (0,0), phase := 0,
      bound := by intros; decide,
      unique := by intros; omega,
      step := by intros; omega
    }, by decide, ⟨Or.inl rfl, Or.inl rfl⟩⟩
  · rintro l ⟨p, _, _⟩
    by_contra! h
    have a := p.bound 0 (by omega)
    have b := p.bound 1 (by omega)
    have := p.unique 0 (by omega) 1 (by omega) (Prod.ext (by omega) (by omega))
    omega

theorem exact_formula {n : ℕ} (hn : 0 < n) :
    IsGreatest {l : ℕ | Attainable n l} (wilson n) := by
  by_cases h : n=1
  · subst n; exact single
  let k := n/2
  have hk : 0 < k := by dsimp [k]; omega
  by_cases e : n%2=0
  · have u : n = 2*k := by dsimp [k]; omega
    rw [wilson,if_neg h,if_pos e,u,show (2*k)^2 = 4*(k*k) by ring]
    exact ⟨Even.make hk,fun _ ⟨p, _, _⟩ => even_upper_bound hk p⟩
  · have u : n = 2*k+1 := by dsimp [k]; omega
    have w : (2*k+1)^2 = 4*(k*k)+4*k+1 := by ring
    have kk : 0 < k*k := Nat.mul_pos hk hk
    rw [wilson,if_neg h,if_neg e,u,show (2*k+1)^2-2*(2*k+1)+3 = 4*(k*k)+2 by rw [w]; omega]
    refine ⟨⟨Odd.make hk, by omega, ?_⟩, fun _ ⟨p, _, start⟩ => odd_upper_bound p start⟩
    rw [Odd.starts]
    exact ⟨Or.inl rfl, Or.inl rfl⟩


end OMA.S_oeis_a157616

theorem OMA.solution : type_of% @OMA.S_oeis_a157616.main := fun _ h => OMA.S_oeis_a157616.exact_formula h
