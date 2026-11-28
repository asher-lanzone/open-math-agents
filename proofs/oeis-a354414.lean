import OMAStatements.S_oeis_a354414

namespace OMA.S_oeis_a354414

private def f (j : ℕ) : ℤ := Nat.fib j

private lemma fadd (i : ℕ) : f (i+2) = f i + f (i+1) := by
  unfold f
  exact_mod_cast (Nat.fib_add_two (n := i))

private lemma fmono {i j : ℕ} (h : i ≤ j) : f i ≤ f j := by
  unfold f
  exact_mod_cast Nat.fib_mono h

private lemma fpos {i : ℕ} (h : 0 < i) : 0 < f i := by
  unfold f
  exact_mod_cast Nat.fib_pos.mpr h

private lemma fc (i : ℕ) : IsCoprime (f i) (f (i+1)) := by
  simpa [Int.isCoprime_iff_nat_coprime, f] using Nat.fib_coprime_fib_succ i

private lemma walk_eq (j : ℕ) (a b : ℤ) :
    walk (j+1) a b = f j*a + f (j+1)*b := by
  induction j generalizing a b with
  | zero => simp [walk, f]
  | succ j ih => rw [walk, ih, fadd]; ring

private lemma square {n a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (han : a ≤ n) (hbn : b ≤ n) (j : ℕ) : Occurs n (walk j a b) := by
  by_cases h : b ≤ a
  · exact ⟨a,b,j,hb,h,han,rfl⟩
  · have h' := square (a := b-a) (b := a) (by omega) ha (by omega) han (j+1)
    simpa [walk] using h'
termination_by (a+b).toNat
decreasing_by omega

private lemma layer {n a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (han : a ≤ n) (hbn : b ≤ n) (j : ℕ) : Occurs n (f j*a + f (j+1)*b) :=
  walk_eq j a b ▸ square ha hb han hbn (j+1)

private lemma equalSeeds {n : ℤ} (hn : 0 < n) (i : ℕ) (hi : 2 ≤ i) :
    Occurs n (n*f i) := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2, by omega⟩
  convert layer hn hn le_rfl le_rfl j using 1
  rw [fadd]; ring

private def threshold (n p q : ℤ) := (n+1)*(p+q)-p*q

private lemma band {n m : ℤ} (j : ℕ) (hj : 1 ≤ j)
    (hp : f (j+1) ≤ n) (hq : n < f (j+2))
    (hl : n*(f (j+1)+f (j+2))-f (j+1)*f (j+2) ≤ m)
    (hu : m < threshold n (f (j+1)) (f (j+2))) : Occurs n m := by
  let r := f j
  let p := f (j+1)
  let q := f (j+2)
  change p ≤ n at hp
  change n < q at hq
  change n*(p+q)-p*q ≤ m at hl
  change m < (n+1)*(p+q)-p*q at hu
  have hqr : q = r+p := fadd j
  have hr : 0 < r := fpos (by omega)
  have hrp : r ≤ p := fmono (by omega)
  have pp : 0 < p := by omega
  have qq : 0 < q := by omega
  obtain ⟨u,v,huv⟩ : IsCoprime p q := fc (j+1)
  let t := (n-m*u)/q
  let x := m*u + t*q
  let y := m*v - t*p
  have rem := Int.emod_add_mul_ediv (n-m*u) q
  have rem0 := Int.emod_nonneg (n-m*u) (by omega : q ≠ 0)
  have remq := Int.emod_lt_of_pos (n-m*u) qq
  have hx : n+1-q ≤ x ∧ x ≤ n := by
    dsimp [x,t]; rw [mul_comm q] at rem; omega
  have eq : m = p*x + q*y := by dsimp [x,y]; linear_combination -m*huv
  have ml : n*p ≤ m := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) qq.le]
  have hy : 0 ≤ y := by
    by_contra! hy; nlinarith [mul_le_mul_of_nonneg_left hx.2 pp.le, mul_neg_of_pos_of_neg qq hy]
  have hyn : y ≤ n := by
    by_contra! h; have h' : n+1 ≤ y := by omega
    nlinarith [mul_le_mul_of_nonneg_left hx.1 pp.le, mul_le_mul_of_nonneg_left h' qq.le]
  by_cases hy0 : y=0
  · have hmn : m=n*p := by nlinarith [mul_le_mul_of_nonneg_left hx.2 pp.le]
    rw [hmn]; exact equalSeeds (by omega) (j+1) (by omega)
  by_cases x0 : 0 < x
  · rw [eq]; exact layer x0 (by omega) hx.2 hyn (j+1)
  have pos : 0 < x+y := by
    have hxr : 1-r ≤ x := by omega
    have hnp := mul_le_mul_of_nonneg_right hp pp.le
    have hsq := mul_self_le_mul_self hr.le hrp
    have h := mul_le_mul_of_nonneg_left hxr hr.le
    by_contra! hxy
    have hbad := mul_nonpos_of_nonneg_of_nonpos qq.le hxy
    nlinarith [show q*(x+y) = m+r*x by rw [eq,hqr]; ring]
  have h := layer (by omega : 0 < y) pos hyn (by omega : x+y≤n) j
  convert h using 1
  change m = r*y+p*(x+y)
  rw [eq,hqr]; ring

private lemma parametrise {n p q x y : ℤ} (c : IsCoprime p q) (hq : 0 < q)
    (e : p*x+q*y = threshold n p q) :
    ∃ t : ℤ, x=n+1+t*q ∧ y=n+1-p-t*p := by
  unfold threshold at e
  have d : q ∣ p*(x-(n+1)) := ⟨n+1-p-y, by linarith only [e]⟩
  obtain ⟨t,ht⟩ := c.symm.dvd_of_dvd_mul_left d
  have hx : x=n+1+t*q := by linarith only [ht]
  refine ⟨t,hx,?_⟩
  apply mul_left_cancel₀ (ne_of_gt hq)
  rw [hx] at e
  linear_combination e

private lemma shifted (j d : ℕ) {a b : ℤ} (ha : 0<a) (hb : 0<b) :
    ∃ x y : ℤ, 0 < x ∧ x < y ∧ walk (j+d+2) a b = f j*x + f (j+1)*y := by
  induction d generalizing a b with
  | zero => exact ⟨b,a+b,hb,by omega,walk_eq j b (a+b)⟩
  | succ d ih => exact ih hb (by omega : 0 < a+b)

private lemma absent {n : ℤ} (j : ℕ) (hj : 1 ≤ j)
    (hp : f (j+1) ≤ n) (hq : n < f (j+2)) :
    ¬ Occurs n (threshold n (f (j+1)) (f (j+2))) := by
  let r := f j
  let p := f (j+1)
  let q := f (j+2)
  change p ≤ n at hp
  change n < q at hq
  have pp : 0 < p := fpos (by omega)
  have qq : 0 < q := fpos (by omega)
  have hr : 0 < r := fpos (by omega)
  have hqr : q=r+p := fadd j
  have hn : 0 ≤ n := by omega
  have hm : n*p < threshold n p q := by
    unfold threshold; nlinarith [mul_nonneg (sub_nonneg.mpr hp) qq.le]
  have hnnp : n ≤ n*p := by nlinarith [mul_nonneg hn (by omega : 0 ≤ p-1)]
  have param := @parametrise n p q
  have cases_t {x y : ℤ} (e : p*x+q*y=threshold n p q) :
      (x ≤ 0 ∧ n < y) ∨ (n < x ∧ y < x ∧ n < x+y) := by
    obtain ⟨t,hx,hy⟩ := param (fc (j+1)) qq e
    by_cases h : t < 0
    · left
      have h' : t ≤ -1 := by omega
      have a := mul_le_mul_of_nonneg_right h' qq.le
      have b := mul_le_mul_of_nonneg_right h' pp.le
      constructor <;> nlinarith
    · right
      have a := mul_nonneg (by omega : 0≤t) qq.le
      have b := mul_nonneg (by omega : 0≤t) pp.le
      have c := mul_nonneg (by omega : 0≤t) (by omega : 0≤q-p)
      constructor <;> [nlinarith; constructor <;> nlinarith]
  rintro ⟨a,b,i,hb,hba,han,e⟩
  change walk i a b = threshold n p q at e
  cases i with
  | zero => change a = _ at e; omega
  | succ i =>
    by_cases he : i < j
    · rw [walk_eq] at e
      have hb' : b ≤ n := by omega
      have hi := fmono (i := i+2) (j := j+1) (by omega)
      have h0 (l : ℕ) : 0 ≤ f l := by unfold f; positivity
      have a' := mul_le_mul_of_nonneg_left han (h0 i)
      have b' := mul_le_mul_of_nonneg_left hb' (h0 (i+1))
      have c := mul_le_mul_of_nonneg_left hi hn
      change n * f (i+2) ≤ n*p at c
      rw [fadd] at c
      nlinarith
    by_cases hprev : i=j
    · subst i; rw [walk_eq] at e
      change r*a+p*b = _ at e
      have t := cases_t (x := b-a) (y := a) (by rw [← e,hqr]; ring)
      omega
    by_cases hcrit : i=j+1
    · subst i; rw [walk_eq] at e
      have t := cases_t e
      omega
    obtain ⟨d,hd⟩ : ∃ d, i+1 = (j+1)+d+2 := ⟨i-j-2,by omega⟩
    rw [hd] at e
    obtain ⟨x,y,hx,hy,eq⟩ := shifted (j+1) d (by omega : 0<a) hb
    have t := cases_t (eq.symm.trans e)
    omega

private lemma enlarge {n n' m : ℤ} (h : n ≤ n') :
    Occurs n m → Occurs n' m := by
  rintro ⟨a,b,j,hb,hba,ha,e⟩
  exact ⟨a,b,j,hb,hba,ha.trans h,e⟩

private lemma cover (n j : ℕ) (hj : 1 ≤ j) (hp : f (j+1) ≤ n) (hq : (n:ℤ) < f (j+2))
    {m : ℤ} (hm : 0 < m) (hu : m < threshold n (f (j+1)) (f (j+2))) :
    Occurs n m := by
  induction n generalizing j with
  | zero =>
    have h := fpos (show 0<j+1 by omega)
    omega
  | succ n ih =>
    push_cast at hp hq hu ⊢
    by_cases hl : ((n:ℤ)+1)*(f (j+1)+f (j+2))-f (j+1)*f (j+2) ≤ m
    · exact band j hj hp hq hl hu
    apply enlarge (n := n) (by omega)
    by_cases prev : f (j+1) ≤ n
    · exact ih j hj prev (by omega) (by unfold threshold; omega)
    have hn : f (j+1) = n+1 := by omega
    obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
    cases i with
    | zero =>
      norm_num [f, Nat.fib_add_two] at hn hl
      omega
    | succ i =>
      have hs := fpos (show 0 < i+1 by omega)
      have he := fadd (i+1)
      change f (i+1+2) = ↑n+1 at hn
      have hp' : f (i+1+1) ≤ n := by omega
      apply ih (i+1) (by omega) hp' (by omega)
      unfold threshold
      have hm' : m < ((n:ℤ)+1)^2 := by
        push Not at hl
        rw [hn] at hl
        linarith only [hl]
      rw [hn]; linarith only [hm']

/-- For consecutive Fibonacci numbers `p ≤ n < q`, the displayed value is the least
positive integer absent from walks whose seeds satisfy `n ≥ a ≥ b ≥ 1`. -/
theorem firstMissing (n k : ℕ) (hk : 2 ≤ k)
    (hp : Nat.fib k ≤ n) (hq : n < Nat.fib (k+1)) :
    IsLeast {m : ℤ | 0 < m ∧ ¬ Occurs n m}
      (((n:ℤ)+1)*(Nat.fib k+Nat.fib (k+1))-(Nat.fib k:ℤ)*Nat.fib (k+1)) := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  change IsLeast _ (threshold n (f (j+1)) (f (j+2)))
  have hp' : f (j+1) ≤ n := by unfold f; exact_mod_cast hp
  have hq' : (n:ℤ) < f (j+2) := by unfold f; exact_mod_cast hq
  refine ⟨⟨?_,absent j (by omega) hp' hq'⟩,?_⟩
  · have p := fpos (show 0<j+1 by omega)
    have q := fpos (show 0<j+2 by omega)
    unfold threshold
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') q.le, mul_nonneg (Int.natCast_nonneg n) p.le]
  · rintro m ⟨hm,hn⟩
    by_contra! h
    exact hn (cover n j (by omega) hp' hq' hm h)

theorem allBounds (n k : ℕ) (hp : Nat.fib k ≤ n) (hq : n < Nat.fib (k+1)) :
    IsLeast {m : ℤ | 0 < m ∧ ¬ Occurs n m}
      (((n:ℤ)+1)*Nat.fib (k+2)-(Nat.fib k:ℤ)*Nat.fib (k+1)) := by
  cases k with
  | zero =>
    have hn : n = 0 := by simpa using hq
    subst n
    simp only [Nat.fib_zero, Nat.fib_two, Nat.cast_zero, Nat.cast_one, zero_add,
      one_mul, zero_mul, sub_zero]
    exact ⟨⟨by norm_num, by rintro ⟨_,_,_,h₁,h₂,h₃,_⟩; omega⟩,
      fun x hx => Int.add_one_le_iff.mpr hx.1⟩
  | succ k =>
    cases k with
    | zero => simp at hp hq; omega
    | succ k =>
      rw [Nat.fib_add_two (n := k+2), Nat.cast_add]
      exact firstMissing n (k+2) (by omega) hp hq

end OMA.S_oeis_a354414

theorem OMA.solution : type_of% @OMA.S_oeis_a354414.main := OMA.S_oeis_a354414.allBounds
