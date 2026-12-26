import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
# The order-three discrepancy problem

`Optimal p` expresses the exact optimum by two inequalities.  The first is attained
by one de Bruijn word, and the second holds for every de Bruijn word.  The order on
pairs matters: both (a,b) and (b,a) are tested, even when one symbol is absent.
-/

namespace DBGoal

/-- The alphabet is `Fin p` and all index additions are taken modulo p³. -/
abbrev Word (p : ℕ) := Fin (p ^ 3) → Fin p

def window {p : ℕ} [NeZero p] (w : Word p) (i : Fin (p ^ 3)) :=
  (w i, w (i+1), w (i+1+1))

def DeBruijn {p : ℕ} [NeZero p] (w : Word p) : Prop :=
  Function.Bijective (window w)

/-- Count the occurrences of a in the cyclic interval starting at i of the given length. -/
def count {n p : ℕ} [NeZero n] (w : Fin n → Fin p) (i : Fin n) (a : Fin p) : ℕ → ℕ
  | 0 => 0
  | k+1 => count w i a k + (if w (i + Fin.ofNat n k) = a then 1 else 0)

/-- D(w) ≤ k. The lengths `l.val+1` range from 1 to n, including one full turn. -/
def AtMost {n p : ℕ} [NeZero n] (w : Fin n → Fin p) (k : ℕ) : Prop :=
  ∀ (i l : Fin n) (a b : Fin p), count w i a (l.val+1) ≤ count w i b (l.val+1) + k

/-- d(p,3) = 3. Nonzero length is required to talk about cyclic indexing. -/
def Optimal (p : ℕ) : Prop :=
  ∃ _ : NeZero p, (∃ w : Word p, DeBruijn w ∧ AtMost w 3) ∧
    (∀ w : Word p, DeBruijn w → ∀ k : ℕ, AtMost w k → 3 ≤ k)

/-- The target statement. -/
def AllPrimes : Prop := ∀ p : ℕ, Nat.Prime p → Optimal p

theorem advance_one {n : ℕ} [NeZero n] (i : Fin n) (k : ℕ) :
    i + Fin.ofNat n (k+1) = i + Fin.ofNat n k + 1 := by
  open Fin.NatCast in
    rw [Fin.ofNat_eq_cast, Fin.ofNat_eq_cast, Nat.cast_succ, add_assoc]

/-- Every de Bruijn word contains aaa and a second symbol b is available. -/
theorem lower_bound {p : ℕ} [NeZero p] (hp : 2 ≤ p) (w : Word p) (h : DeBruijn w)
    (k : ℕ) (hu : AtMost w k) : 3 ≤ k := by
  let a : Fin p := ⟨0, by omega⟩
  let b : Fin p := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  obtain ⟨i, hi⟩ := h.2 (a, a, a)
  simp only [window, Prod.mk.injEq] at hi
  have hn : 2 < p ^ 3 := lt_of_lt_of_le (by decide : 2 < 2 ^ 3) (Nat.pow_le_pow_left hp _)
  have step := hu i ⟨2, hn⟩ a b
  have h0 : i + Fin.ofNat (p^3) 0 = i := by exact add_zero i
  have h1 : i + Fin.ofNat (p^3) 1 = i+1 := by rw [advance_one i 0, h0]
  have h2 : i + Fin.ofNat (p^3) 2 = i+1+1 := by rw [advance_one i 1, h1]
  simpa only [count, h2, h1, h0, hi.1, hi.2.1, hi.2.2, ite_true, ite_eq_right hab,
    Nat.zero_add] using step

theorem optimal_of_word {p : ℕ} [NeZero p] (hp : 2 ≤ p) (w : Word p) (h : DeBruijn w)
    (hu : AtMost w 3) : Optimal p :=
  ⟨inferInstance, ⟨w, h, hu⟩, lower_bound hp⟩

section Cyclic

variable {n p : ℕ} [NeZero n]

/-- The change of the a-coordinate when traversing an edge ending in s. -/
def unit (s a : Fin p) : ℤ := if s = a then 1 else 0

/-- The pair coordinate of a lifted vertex is independent of the chosen representative. -/
def Tracks (w : Fin n → Fin p) (a b : Fin p) (f : Fin n → ℤ) : Prop :=
  ∀ i, f (i+1) = f i + unit (w i) a - unit (w i) b

/-- Positions are indexed immediately before the symbol, so the end index is i + l. -/
theorem telescope {w : Fin n → Fin p} {a b : Fin p} {f : Fin n → ℤ}
    (h : Tracks w a b f) (i : Fin n) (l : ℕ) :
    (count w i a l : ℤ) - count w i b l = f (i + Fin.ofNat n l) - f i := by
  induction l with
  | zero =>
    rw [show i + Fin.ofNat n 0 = i from add_zero i]
    simp [count]
  | succ l ih =>
    rw [count, count, advance_one, h]
    unfold unit
    split <;> split <;> omega

theorem atMost_of_tracks {w : Fin n → Fin p} {k : ℕ}
    (h : ∀ a b : Fin p, a ≠ b → ∃ (f : Fin n → ℤ) (m : ℤ),
      Tracks w a b f ∧ ∀ i, m ≤ f i ∧ f i ≤ m + k) :
    AtMost w k := by
  intro i l a b
  by_cases hab : a = b
  · subst b
    exact Nat.le_add_right _ _
  obtain ⟨f, m, step, width⟩ := h a b hab
  have hdiff := telescope step i (l.val+1)
  have hlo := (width i).1
  have hhi := (width (i + Fin.ofNat n (l.val+1))).2
  omega

end Cyclic

/-- Data used *after* finding an Euler tour.  Positions are represented by integer
vectors.  The arbitrary common offset on each edge accounts for the quotient by
constant vectors.  It is enough to bound the differences at sources. -/
structure Lifted (p : ℕ) (E V : Type*) where
  src : E → V
  dst : E → V
  label : E ≃ (Fin p × Fin p × Fin p)
  pair : V → (Fin p × Fin p)
  pos : V → Fin p → ℤ
  m : Fin p → Fin p → ℤ
  first : ∀ e, pair (src e) = ((label e).1, (label e).2.1)
  last : ∀ e, pair (dst e) = ((label e).2.1, (label e).2.2)
  step : ∀ e, ∃ c : ℤ, ∀ a, pos (dst e) a = pos (src e) a + unit (label e).2.2 a + c
  width : ∀ e a b, a ≠ b →
    m a b ≤ pos (src e) a - pos (src e) b ∧ pos (src e) a - pos (src e) b ≤ m a b + 3

section Tour

variable {p : ℕ} [NeZero p] {E V : Type*} (G : Lifted p E V) (enum : Fin (p^3) ≃ E)

/-- Output the last symbol of each label. -/
def readTour : Word p := fun i => (G.label (enum i)).2.2

theorem deBruijn_of_tour (adj : ∀ i, G.src (enum (i+1)) = G.dst (enum i)) :
    DeBruijn (readTour G enum) := by
  have overlap (i : Fin (p^3)) :
      (G.label (enum (i+1))).1 = (G.label (enum i)).2.1 ∧
      (G.label (enum (i+1))).2.1 = (G.label (enum i)).2.2 := by
    have h := G.first (enum (i+1))
    rw [adj, G.last] at h
    exact Prod.mk.inj h.symm
  have hw : window (readTour G enum) =
      G.label ∘ enum ∘ (fun i : Fin (p^3) => i+1+1) := by
    funext i
    apply Prod.ext
    · exact ((overlap i).2.symm.trans (overlap (i+1)).1.symm)
    · exact Prod.ext (overlap (i+1)).2.symm rfl
  unfold DeBruijn
  rw [hw]
  apply G.label.bijective.comp
  apply enum.bijective.comp
  constructor
  · intro i j h
    exact add_right_cancel (add_right_cancel h)
  · intro i
    exact ⟨i-1-1, by simp⟩

theorem atMost_of_tour (adj : ∀ i, G.src (enum (i+1)) = G.dst (enum i)) :
    AtMost (readTour G enum) 3 := by
  apply atMost_of_tracks
  intro a b hab
  refine ⟨fun i => G.pos (G.src (enum i)) a - G.pos (G.src (enum i)) b,
    G.m a b, ?_, fun i => G.width (enum i) a b hab⟩
  intro i
  obtain ⟨c, hc⟩ := G.step (enum i)
  dsimp [readTour]
  rw [adj, hc, hc]
  omega

/-- Lemma 2 from the existence of the tour onwards, including the lower bound. -/
theorem optimal_of_tour (hp : 2 ≤ p)
    (tour : ∃ e : Fin (p^3) ≃ E, ∀ i, G.src (e (i+1)) = G.dst (e i)) :
    Optimal p := by
  obtain ⟨e, adj⟩ := tour
  exact optimal_of_word hp (readTour G e) (deBruijn_of_tour G e adj) (atMost_of_tour G e adj)

end Tour

#print axioms lower_bound
#print axioms telescope
#print axioms optimal_of_tour

end DBGoal
