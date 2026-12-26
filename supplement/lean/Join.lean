import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Blocks are lists. Only the vertices between two
letters of the same block are needed for the joining argument. The projection
q can in particular take count vectors modulo the all-ones direction. -/
namespace DBJoin

variable {F P C J : Type*} [Field F]

/-- The reference word, read only at indices 0 through p. -/
def refLetter : ℕ → F
  | 0 => 0
  | 1 => -1 / 2
  | n+2 => -1 / ((n : F) + 1)

def letter (a x : F) (i : ℕ) : F := a + 2 * (a - x) * refLetter i

def block (p : ℕ) (a x : F) : List F :=
  (List.range (p + 1)).map (letter a x)

def prior (d : ℕ → F) (t : ℕ) : List F := (List.range t).map d

omit [Field F] in
theorem prior_three (d : ℕ → F) (t : ℕ) :
    prior d (t+3) = prior d t ++ [d t, d (t+1), d (t+2)] := by
  simp only [prior, List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
    List.singleton_append]
  rfl

def five (a x : F) : List F :=
  [letter a x 0, letter a x 1, letter a x 2, letter a x 3, letter a x 4]

def two (b y : F) : List F := [letter b y 0, letter b y 1]

theorem starts_five {p : ℕ} (hp : 5 ≤ p) (a x : F) :
    ∃ s, block p a x = five a x ++ s := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp
  rw [block, hk, Nat.add_assoc, List.range_add, List.map_append]
  refine ⟨((List.range (k+1)).map (fun n => 5+n)).map (letter a x), ?_⟩
  rfl

theorem starts_two {p : ℕ} (hp : 5 ≤ p) (a x : F) :
    ∃ s, block p a x = two a x ++ s := by
  obtain ⟨s, hs⟩ := starts_five hp a x
  rw [hs]
  exact ⟨[letter a x 2, letter a x 3, letter a x 4] ++ s, rfl⟩

/-- Local matching as in Lemma 6, with a=d(t+1), b=d(t). -/
structure MatchAt (p : ℕ) (d : ℕ → F) (t : ℕ) (a b : F) : Prop where
  time : t + 3 < p
  first : a ≠ d t
  second : b ≠ d (t+3)
  pair : (letter a (d t) 3, letter a (d t) 4) =
    (letter b (d (t+3)) 0, letter b (d (t+3)) 1)
  multiplicity : (prior d t ++ five a (d t)).Perm (prior d (t+3) ++ two b (d (t+3)))

section Pattern

variable (β α : F)

theorem first_five (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    five β (β + 3*α) = [β, β+3*α, β+6*α, β+3*α, β+2*α] := by
  have htwo : (1 : F) + 1 = 2 := by ring
  have hthree : (2 : F) + 1 = 3 := by ring
  simp [five, letter, refLetter, htwo, hthree]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, ← neg_div, div_eq_iff h2]
    ring
  · ring
  · rw [← mul_div_assoc, ← neg_div, div_eq_iff h2]
    ring
  · rw [← mul_div_assoc, ← neg_div, div_eq_iff h3]
    ring

theorem first_two (h2 : (2 : F) ≠ 0) :
    two (β + 3*α) (β + 2*α) = [β + 3*α, β + 2*α] := by
  simp [two, letter, refLetter]
  field_simp [h2]
  ring

theorem pattern_match (p : ℕ) (d : ℕ → F) (t : ℕ) (ht : t+3 < p)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hα : α ≠ 0)
    (d0 : d t = β+3*α) (d1 : d (t+1) = β)
    (d2 : d (t+2) = β+6*α) (d3 : d (t+3) = β+2*α) :
    MatchAt p d t β (β+3*α) := by
  have h5 := first_five β α h2 h3
  have h2' := first_two β α h2
  refine ⟨ht, ?_, ?_, ?_, ?_⟩
  · rw [d0]
    exact fun he => mul_ne_zero h3 hα (add_left_cancel (show β + 3*α = β + 0 by rw [add_zero]; exact he.symm))
  · rw [d3]
    intro he
    apply hα
    calc
      α = (β + 3*α) - (β + 2*α) := by ring
      _ = 0 := sub_eq_zero.mpr he
  · rw [d0, d3]
    simp only [five, List.cons.injEq, and_true] at h5
    simp only [two, List.cons.injEq, and_true] at h2'
    rw [h5.2.2.2.1, h5.2.2.2.2, h2'.1, h2'.2]
  · rw [prior_three, d0, d1, d2, d3, h5, h2', List.append_assoc]
    apply List.Perm.append_left
    exact List.Perm.swap _ _ _

theorem pattern_classes (d c : ℕ → F) (t : ℕ) (u : F)
    (hβ : β = c t + u)
    (hc : ∀ i, i < t + 3 → c (i+1) = 3*c i - 2*d i)
    (d0 : d t = β+3*α) (d1 : d (t+1) = β) (d2 : d (t+2) = β+6*α) :
    β - c t = u ∧ (β+3*α) - c (t+3) = 27*u + 69*α := by
  rw [hc (t+2) (by omega), hc (t+1) (by omega), hc t (by omega), d0, d1, d2, hβ]
  constructor <;> ring

end Pattern

section Lift
variable [DecidableEq F]

/-- Take the list's multiplicity vector in ℤ^F and project to any position space. -/
def position (q : (F → ℤ) → P) (w : List F) : P :=
  q (fun x => (w.count x : ℤ))

omit [Field F] in
theorem position_perm (q : (F → ℤ) → P) {v w : List F} (h : v.Perm w) :
    position q v = position q w := by
  apply congrArg q
  funext x
  rw [h.count_eq x]

omit [Field F] in
theorem prior_position (q : (F → ℤ) → P) (d : ℕ → F) (t : ℕ) (w : List F)
    (hd : (prior d t).Nodup) :
    position q (prior d t ++ w) =
    q (fun x => (if x ∈ prior d t then (1 : ℤ) else 0) + (w.count x : ℤ)) := by
  apply congrArg q
  funext x
  rw [List.count_append]
  by_cases h : x ∈ prior d t
  · simp [List.count_eq_one_of_mem hd h, h]
  · simp [List.count_eq_zero_of_not_mem h, h]

/-- An internal block vertex, witnessed by a split of the *whole* p+1 word.
The function idx labels the cycle containing the state (t,a). -/
def Inside (q : (F → ℤ) → P) (p : ℕ) (d : ℕ → F) (idx : ℕ → F → J)
    (j : J) (v : (F × F) × P) : Prop :=
  ∃ (t : ℕ) (a : F) (l r : List F), t < p ∧ a ≠ d t ∧ idx t a = j ∧
    block p a (d t) = l ++ [v.1.1, v.1.2] ++ r ∧
    position q (prior d t ++ (l ++ [v.1.1, v.1.2])) = v.2

def Shares {V : Type*} (occ : J → V → Prop) (i j : J) : Prop :=
  ∃ v, occ i v ∧ occ j v

theorem local_join (q : (F → ℤ) → P) {p : ℕ} (hp : 5 ≤ p) {d : ℕ → F}
    (idx : ℕ → F → J) {t : ℕ} {a b : F} (h : MatchAt p d t a b) :
    Shares (Inside q p d idx) (idx t a) (idx (t+3) b) := by
  obtain ⟨l, hl⟩ := starts_five hp a (d t)
  obtain ⟨r, hr⟩ := starts_two hp b (d (t+3))
  have ht := h.time
  refine ⟨((letter a (d t) 3, letter a (d t) 4), position q (prior d t ++ five a (d t))),
    ⟨t, a, [letter a (d t) 0, letter a (d t) 1, letter a (d t) 2], l,
      by omega, h.first, rfl, hl, rfl⟩, ?_⟩
  rw [h.pair, position_perm q h.multiplicity]
  exact ⟨t+3, b, [], r, ht, h.second, rfl, hr, rfl⟩

end Lift

section Graph

variable {V E : Type*}

/-- The class graph is undirected: the equivalence closure of the oriented
list of joins expresses exactly the existence of undirected paths. -/
def Connected (edges : C → C → Prop) : Prop :=
  ∀ x y, Relation.EqvGen edges x y

theorem transport (occ : J → V → Prop) (e : J ≃ C) {edges : C → C → Prop}
    (hc : Connected edges)
    (hs : ∀ x y, edges x y → Shares occ (e.symm x) (e.symm y)) :
    ∀ i j, Relation.ReflTransGen (Shares occ) i j := by
  let _ : Std.Symm (Shares occ) := ⟨by
    rintro _ _ ⟨v, h, k⟩
    exact ⟨v, k, h⟩⟩
  have lift (x y : C) (h : Relation.EqvGen edges x y) :
      Relation.ReflTransGen (Shares occ) (e.symm x) (e.symm y) := by
    induction h with
    | rel x y h => exact .single (hs x y h)
    | refl => exact .refl
    | symm _ _ _ ih => exact Std.Symm.symm _ _ ih
    | trans _ _ _ _ _ ih jk => exact ih.trans jk
  intro i j
  simpa using lift _ _ (hc (e i) (e j))

/-- Closed walks may also contain other vertices. Here it suffices that the
internal witnesses are realized by edge targets. The conclusion is the
connectivity hypothesis for the Euler-tour construction. -/
theorem to_targets (occ : J → V → Prop) (part : E → J) (dst : E → V)
    (realized : ∀ j v, occ j v → ∃ x, part x = j ∧ dst x = v)
    (hc : ∀ i j, Relation.ReflTransGen (Shares occ) i j) :
    ∀ i j, Relation.ReflTransGen
      (fun i j => ∃ x y, part x = i ∧ part y = j ∧ dst x = dst y) i j := by
  intro i j
  have h := hc i j
  induction h with
  | refl => exact .refl
  | tail _ h ij =>
    obtain ⟨v, hv, hw⟩ := h
    obtain ⟨x, hx, hvx⟩ := realized _ v hv
    obtain ⟨y, hy, hvy⟩ := realized _ v hw
    exact ij.tail ⟨x, y, hx, hy, hvx.trans hvy.symm⟩

end Graph

section Certificate
variable [DecidableEq F]

def certEdges (d c : ℕ → F) (cls : F → C) (times : Set ℕ) (x y : C) : Prop :=
  ∃ t ∈ times, x = cls (d (t+1) - c t) ∧ y = cls (d t - c (t+3))

/-- The local and graph tests imply connectivity via shared lifted vertices. The label
equivalence and its value on states come from the closed orbit theorem. -/
theorem certificate_connected (q : (F → ℤ) → P) {p : ℕ} (hp : 5 ≤ p)
    (d c : ℕ → F) (cls : F → C) (idx : ℕ → F → J) (e : J ≃ C)
    (label : ∀ t, t < p → ∀ a, e (idx t a) = cls (a - c t))
    (times : Set ℕ)
    (checks : ∀ t ∈ times, MatchAt p d t (d (t+1)) (d t))
    (hc : Connected (certEdges d c cls times)) :
    ∀ i j, Relation.ReflTransGen (Shares (Inside q p d idx)) i j := by
  apply transport _ e hc
  rintro _ _ ⟨t, ht, rfl, rfl⟩
  have hi := (checks t ht).time
  rw [← label t (by omega), ← label (t+3) hi, e.symm_apply_apply, e.symm_apply_apply]
  exact local_join q hp idx (checks t ht)

/-- A single pattern of Lemma 7 yields the advertised edge even without a certificate. -/
theorem pattern_join (q : (F → ℤ) → P) {p : ℕ} (hp : 5 ≤ p)
    (d c : ℕ → F) (cls : F → C) (idx : ℕ → F → J) (e : J ≃ C)
    (label : ∀ t, t < p → ∀ a, e (idx t a) = cls (a - c t))
    (t : ℕ) (ht : t+3 < p) (β u α : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hα : α ≠ 0)
    (hβ : β = c t + u)
    (hc : ∀ i, i < t + 3 → c (i+1) = 3*c i - 2*d i)
    (d0 : d t = β+3*α) (d1 : d (t+1) = β)
    (d2 : d (t+2) = β+6*α) (d3 : d (t+3) = β+2*α) :
    Shares (Inside q p d idx) (e.symm (cls u)) (e.symm (cls (27*u+69*α))) := by
  have h := pattern_match β α p d t ht h2 h3 hα d0 d1 d2 d3
  obtain ⟨ha, hb⟩ := pattern_classes β α d c t u hβ hc d0 d1 d2
  have ha' := (label t (by omega) β).trans (congrArg cls ha)
  have hb' := (label (t+3) ht (β+3*α)).trans (congrArg cls hb)
  rw [← ha', ← hb', e.symm_apply_apply, e.symm_apply_apply]
  exact local_join q hp idx h

end Certificate

#print axioms pattern_join
#print axioms certificate_connected
#print axioms to_targets

end DBJoin
