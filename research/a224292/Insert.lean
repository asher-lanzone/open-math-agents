import Std

namespace A224292.Insert

abbrev Word := List Nat

inductive Direction where
  | up
  | down
deriving DecidableEq, Repr

def Direction.matches : Direction → Nat → Nat → Bool
  | .up, x, y => decide (x < y)
  | .down, x, y => decide (y < x)

def larger (x : Nat) (w : Word) := w.filter (fun y => decide (x < y))

/-- Counts ordered choices of two positions with the chosen comparison. -/
def pairs (d : Direction) : Word → Nat
  | [] => 0
  | c :: rest => rest.countP (d.matches c) + pairs d rest

/-- Counts 123 (up) or 132 (down). -/
def triples (d : Direction) : Word → Nat
  | [] => 0
  | b :: rest => pairs d (larger b rest) + triples d rest

/-- Counts 1234 (up) or 1243 (down). -/
def quads (d : Direction) : Word → Nat
  | [] => 0
  | a :: rest => triples d (larger a rest) + quads d rest

/-- Sum over positions, giving the scoring function the letter and strictly later positions. -/
def sumPositions (f : Nat → Word → Nat) : Word → Nat
  | [] => 0
  | x :: s => f x s + sumPositions f s

def quadPositions (d : Direction) (w : Word) : Nat :=
  sumPositions (fun a s =>
    sumPositions (fun b t => if a < b then
      sumPositions (fun c u => if b < c then
        u.countP (fun e => decide (b < e) && d.matches c e)
        else 0) t
      else 0) s) w

private theorem pairs_positions (d : Direction) (b : Nat) (s : Word) :
    pairs d (larger b s) =
      sumPositions (fun c u => if b < c then
        u.countP (fun e => decide (b < e) && d.matches c e) else 0) s := by
  induction s with
  | nil => rfl
  | cons c u ih =>
    by_cases hc : b < c <;>
      simp [larger, hc, pairs, sumPositions, List.countP_filter, Bool.and_comm] at *
    all_goals exact ih

private theorem larger_nested {a b : Nat} (hab : a < b) (w : Word) :
    larger b (larger a w) = larger b w := by
  induction w with
  | nil => rfl
  | cons x s ih =>
    by_cases hbx : b < x
    · simp [larger, hbx, Nat.lt_trans hab hbx] at *
      exact ih
    · by_cases hax : a < x <;> simp [larger, hbx, hax] at * <;> exact ih

private theorem triples_positions (d : Direction) (a : Nat) (s : Word) :
    triples d (larger a s) =
      sumPositions (fun b t => if a < b then
        sumPositions (fun c u => if b < c then
          u.countP (fun e => decide (b < e) && d.matches c e) else 0) t
        else 0) s := by
  induction s with
  | nil => rfl
  | cons b t ih =>
    by_cases hab : a < b
    · have he : larger a (b :: t) = b :: larger a t := by simp [larger, hab]
      simp only [he, triples, larger_nested hab, pairs_positions, ih, sumPositions, if_pos hab]
    · have he : larger a (b :: t) = larger a t := by simp [larger, hab]
      simp only [he, ih, sumPositions, if_neg hab, Nat.zero_add]

theorem quads_eq_quadPositions (d : Direction) (w : Word) :
    quads d w = quadPositions d w := by
  induction w with
  | nil => rfl
  | cons a s ih => simp only [quads, quadPositions, sumPositions, triples_positions] at *; omega

theorem quads_insert (d : Direction) (pre suf : Word) (m : Nat)
    (hm : ∀ x ∈ pre ++ suf, m < x) :
    quads d (pre ++ m :: suf) = quads d (pre ++ suf) + triples d suf := by
  induction pre with
  | nil =>
    have h : larger m suf = suf := List.filter_eq_self.mpr (by simpa using hm)
    simp [quads, h, Nat.add_comm]
  | cons a pre ih =>
    have ha : m < a := hm a (by simp)
    have tail : ∀ x ∈ pre ++ suf, m < x := fun x hx => hm x (by simp [hx])
    have h : larger a (pre ++ m :: suf) = larger a (pre ++ suf) := by
      simp [larger, List.filter_append, Nat.not_lt.mpr (Nat.le_of_lt ha)]
    simp only [List.cons_append, quads, h, ih tail]
    omega

def Light (w : Word) : Prop := w.length < 2

def TwoDescending (w : Word) : Prop := ∃ x y, w = [x,y] ∧ y < x

/-- At every suffix head, fewer than two later letters exceed that head. -/
def NoHeavy : Word → Prop
  | [] => True
  | b :: rest => Light (larger b rest) ∧ NoHeavy rest

theorem noHeavy_iff_all_splits (w : Word) :
    NoHeavy w ↔ ∀ p b s, w = p ++ b :: s → (larger b s).length < 2 := by
  induction w with
  | nil =>
    constructor
    · intro _ p b s h
      cases p <;> simp at h
    · intro _; trivial
  | cons x t ih =>
    constructor
    · rintro ⟨hx, ht⟩ p b s h
      cases p with
      | nil => cases h; exact hx
      | cons y p =>
        exact ih.mp ht p b s (List.cons.inj h).2
    · intro h
      exact ⟨h [] x t rfl, ih.mpr (fun p b s he => h (x :: p) b s (by simp [he]))⟩

/-- Exactly one suffix head is heavy, and its two larger letters descend. -/
def OneHeavyDescending : Word → Prop
  | [] => False
  | b :: rest =>
    (TwoDescending (larger b rest) ∧ NoHeavy rest) ∨
    (Light (larger b rest) ∧ OneHeavyDescending rest)

private theorem count_comparisons (x : Nat) (w : Word) (h : x ∉ w) :
    w.countP (Direction.up.matches x) + w.countP (Direction.down.matches x) = w.length := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    have hxy : x ≠ y := fun he => h (by simp [he])
    have ht := ih (fun hx => h (List.mem_cons_of_mem _ hx))
    rcases Nat.lt_or_gt_of_ne hxy with hlt | hgt
    · simp [Direction.matches, hlt, Nat.not_lt.mpr (Nat.le_of_lt hlt)] at *
      omega
    · simp [Direction.matches, hgt, Nat.not_lt.mpr (Nat.le_of_lt hgt)] at *
      omega

private theorem pairs_step (x : Nat) (w : Word) (h : x ∉ w) :
    pairs .up (x :: w) + pairs .down (x :: w) =
      w.length + (pairs .up w + pairs .down w) := by
  have := count_comparisons x w h
  simp only [pairs]
  omega

private theorem pairs_zero (w : Word) (h : w.Nodup) :
    (pairs .up w = 0 ∧ pairs .down w = 0) ↔ Light w := by
  cases w with
  | nil => simp [pairs, Light]
  | cons x w =>
    have hs := pairs_step x w (List.nodup_cons.mp h).1
    cases w with
    | nil => simp [pairs, Light]
    | cons y w =>
      simp [Light] at *
      omega

private theorem pairs_one (w : Word) (h : w.Nodup) :
    (pairs .up w = 0 ∧ pairs .down w = 1) ↔ TwoDescending w := by
  cases w with
  | nil => simp [pairs, TwoDescending]
  | cons x w =>
    have hs := pairs_step x w (List.nodup_cons.mp h).1
    cases w with
    | nil => simp [pairs, TwoDescending]
    | cons y w =>
      cases w with
      | nil =>
        by_cases hy : y < x
        · simp [pairs, Direction.matches, TwoDescending, hy, Nat.not_lt.mpr (Nat.le_of_lt hy)]
          exact ⟨x, y, ⟨rfl, rfl⟩, hy⟩
        · simp [pairs, Direction.matches, TwoDescending, hy, Nat.le_of_not_gt hy]
      | cons z w =>
        simp [TwoDescending] at *
        omega

theorem triples_zero (w : Word) (hw : w.Nodup) :
    (triples .up w = 0 ∧ triples .down w = 0) ↔ NoHeavy w := by
  induction w with
  | nil => simp [triples, NoHeavy]
  | cons b rest ih =>
    have ht := (List.nodup_cons.mp hw).2
    have hp := pairs_zero (larger b rest) (ht.filter _)
    have hr := ih ht
    simp only [triples, NoHeavy, ← hp, ← hr]
    omega

theorem triples_one (w : Word) (hw : w.Nodup) :
    (triples .up w = 0 ∧ triples .down w = 1) ↔ OneHeavyDescending w := by
  induction w with
  | nil => simp [triples, OneHeavyDescending]
  | cons b rest ih =>
    have ht := (List.nodup_cons.mp hw).2
    have hp₀ := pairs_zero (larger b rest) (ht.filter _)
    have hp₁ := pairs_one (larger b rest) (ht.filter _)
    have hr₀ := triples_zero rest ht
    have hr₁ := ih ht
    simp only [triples, OneHeavyDescending, ← hp₀, ← hp₁, ← hr₀, ← hr₁]
    omega

theorem preserves_avoidance (pre suf : Word) (m : Nat)
    (hm : ∀ x ∈ pre ++ suf, m < x) (hs : suf.Nodup)
    (hu : quads .up (pre ++ suf) = 0) (hd : quads .down (pre ++ suf) = 0) :
    (quads .up (pre ++ m :: suf) = 0 ∧ quads .down (pre ++ m :: suf) = 0) ↔
      NoHeavy suf := by
  simpa [quads_insert _ pre suf m hm, hu, hd] using triples_zero suf hs

theorem first_single_1243 (pre suf : Word) (m : Nat)
    (hm : ∀ x ∈ pre ++ suf, m < x) (hs : suf.Nodup)
    (hu : quads .up (pre ++ suf) = 0) (hd : quads .down (pre ++ suf) = 0) :
    (quads .up (pre ++ m :: suf) = 0 ∧ quads .down (pre ++ m :: suf) = 1) ↔
      OneHeavyDescending suf := by
  simpa [quads_insert _ pre suf m hm, hu, hd] using triples_one suf hs

example : quadPositions .down [5, 0, 2, 4, 1, 3] = 1 ∧
    quadPositions .up [5, 0, 2, 4, 1, 3] = 0 := by decide

#print axioms quads_eq_quadPositions
#print axioms noHeavy_iff_all_splits
#print axioms preserves_avoidance
#print axioms first_single_1243

end A224292.Insert
