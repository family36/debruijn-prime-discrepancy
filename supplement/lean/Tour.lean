import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Finset.Max

/-!
# Joining closed walks sharing vertices

The type `E` indexes edge occurrences, so parallel edges and loops are allowed.
A permutation `f` satisfying `src (f e) = dst e` describes a family of closed
walks. We join the walks by exchanging successors at a shared target vertex.
The final theorem `DBTour.tour` enumerates the edges in cyclic order.
-/

namespace DBTour

open Equiv Equiv.Perm

variable {E V I : Type*}

section Splice

variable [Finite E]

/-- If each step of `f` stays in a cycle of `g`, every cycle of `f` does. -/
theorem preservesCycles {f g : Perm E} (h : ∀ x, g.SameCycle x (f x)) {x y : E}
    (hxy : f.SameCycle x y) : g.SameCycle x y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n with
  | zero => exact SameCycle.rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (h _)

/-- Exchanging the successors of two edges from different walks joins them. -/
theorem splice [DecidableEq E] (f : Perm E) (x y : E) (h : ¬f.SameCycle x y) :
    (f * swap x y).SameCycle x y := by
  let g := f * swap x y
  -- From y we now enter the old walk at f x. Until it returns to x, nothing
  -- along that walk can have changed, since y belongs to a different walk.
  by_contra hn
  have reach (n : ℕ) : g.SameCycle y ((f ^ n) (f x)) := by
    induction n with
    | zero =>
      have hy : g.SameCycle y (g y) := (SameCycle.refl g y).apply_right
      simpa [g] using hy
    | succ n ih =>
      have nx : (f ^ n) (f x) ≠ x := fun he => hn (he ▸ ih.symm : g.SameCycle x y)
      have ny : (f ^ n) (f x) ≠ y := by
        intro he
        exact h (he ▸ ((SameCycle.refl f x).apply_right.pow_right (n := n)))
      rw [pow_succ', Perm.mul_apply]
      have step := ih.apply_right
      rw [show g ((f ^ n) (f x)) = f ((f ^ n) (f x)) from
        congrArg f (swap_apply_of_ne_of_ne nx ny)] at step
      exact step
  obtain ⟨n, hn'⟩ := (SameCycle.refl f x).apply_left.exists_nat_pow_eq
  exact hn (hn' ▸ (reach n).symm : g.SameCycle x y)

/-- A splice at different cycles never splits any old cycle. -/
theorem splice_keeps [DecidableEq E] (f : Perm E) (x y : E) (h : ¬f.SameCycle x y)
    {a b : E} (hab : f.SameCycle a b) : (f * swap x y).SameCycle a b := by
  apply preservesCycles _ hab
  intro z
  have hs : (f * swap x y).SameCycle z (swap x y z) := by
    by_cases hx : z = x
    · rw [hx, swap_apply_left]
      exact splice f x y h
    by_cases hy : z = y
    · rw [hy, swap_apply_right]
      exact (splice f x y h).symm
    rw [swap_apply_of_ne_of_ne hx hy]
  simpa only [Perm.mul_apply, swap_apply_self] using hs.apply_right

end Splice

section Maximize

variable [Fintype E]

/-- Among compatible permutations, maximize the number of pairs in the same
cycle. In a maximizer all edges arriving at any given vertex are in one cycle. -/
theorem joinedAtTargets (src dst : E → V) (f : Perm E) (hf : ∀ e, src (f e) = dst e) :
    ∃ g : Perm E, (∀ e, src (g e) = dst e) ∧ ∀ x y, dst x = dst y → g.SameCycle x y := by
  classical
  let candidates := Finset.univ.filter (fun g : Perm E => ∀ e, src (g e) = dst e)
  let pairs := fun g : Perm E => Finset.univ.filter (fun p : E × E => g.SameCycle p.1 p.2)
  have mem (g : Perm E) : g ∈ candidates ↔ ∀ e, src (g e) = dst e := by
    simp [candidates]
  have pm (g : Perm E) (p : E × E) : p ∈ pairs g ↔ g.SameCycle p.1 p.2 := by
    simp [pairs]
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image candidates (fun g => (pairs g).card)
    ⟨f, (mem f).mpr hf⟩
  refine ⟨g, (mem g).mp hg, ?_⟩
  intro x y hxy
  by_contra hn
  let g' := g * swap x y
  have hg' : g' ∈ candidates := by
    apply (mem _).mpr
    intro z
    rw [show g' z = g (swap x y z) from rfl, (mem g).mp hg]
    by_cases hx : z = x
    · simpa only [hx, swap_apply_left] using hxy.symm
    by_cases hy : z = y
    · simpa only [hy, swap_apply_right] using hxy
    rw [swap_apply_of_ne_of_ne hx hy]
  have grow : pairs g ⊂ pairs g' := by
    refine Finset.ssubset_def.mpr ⟨fun p hp => (pm _ _).mpr
      (splice_keeps g x y hn ((pm _ _).mp hp)), ?_⟩
    intro sub
    exact hn ((pm g (x,y)).mp (sub ((pm g' (x,y)).mpr (splice g x y hn))))
  exact (Nat.not_lt_of_ge (hmax g' hg')) (Finset.card_lt_card grow)

end Maximize

/-- Connectivity of the graph of walks, written as in the original hypothesis.
Its vertices are the walk indices. An adjacency witness consists of two
edge occurrences whose end vertices coincide. -/
def Joined (dst : E → V) (part : E → I) : Prop :=
  ∀ i j, Relation.ReflTransGen
    (fun i j => ∃ x y, part x = i ∧ part y = j ∧ dst x = dst y) i j

/-- A connected cover by closed walks admits a single Euler circuit. The
original successors may change, but the start and end of each edge do not. -/
theorem singleCycle [Fintype E] (src dst : E → V) (f : Perm E)
    (hf : ∀ e, src (f e) = dst e) (part : E → I)
    (hc : ∀ x y, part x = part y → f.SameCycle x y) (hH : Joined dst part) :
    ∃ g : Perm E, (∀ e, src (g e) = dst e) ∧ ∀ x y, g.SameCycle x y := by
  obtain ⟨g, hg, sameDst⟩ := joinedAtTargets src dst f hf
  have step (x : E) : g.SameCycle x (f x) := by
    have hx : dst x = dst (g.symm (f x)) := by
      rw [← hg (g.symm (f x)), apply_symm_apply, hf]
    exact (sameDst _ _ hx).of_symm_apply_right
  have samePart (x y : E) (h : part x = part y) : g.SameCycle x y :=
    preservesCycles step (hc x y h)
  refine ⟨g, hg, ?_⟩
  intro x y
  have along (j : I) (path : Relation.ReflTransGen
      (fun i j => ∃ a b, part a = i ∧ part b = j ∧ dst a = dst b) (part x) j) :
      ∀ z, part z = j → g.SameCycle x z := by
    induction path with
    | refl => exact fun z hz => samePart x z hz.symm
    | tail _ edge ih =>
      obtain ⟨a, b, ha, hb, he⟩ := edge
      intro z hz
      exact ((ih a ha).trans (sameDst a b he)).trans (samePart b z (hb.trans hz.symm))
  exact along _ (hH _ _) y rfl

/-- Enumeration of a single orbit. The compatibility includes the wrap at
the last index, even for a one-edge tour. -/
theorem enumerate [Fintype E] {n : ℕ} [NeZero n] (hn : Fintype.card E = n)
    (g : Perm E) (hc : ∀ x y, g.SameCycle x y) :
    ∃ enum : Fin n ≃ E, ∀ i, enum (i + 1) = g (enum i) := by
  have hpos : 0 < Fintype.card E := hn.symm ▸ NeZero.pos n
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hpos
  have hcycle : g.IsCycleOn (↑(Finset.univ : Finset E) : Set E) := by
    rw [Finset.coe_univ]
    exact ⟨Set.bijOn_univ.mpr g.bijective, fun _ _ _ _ => hc _ _⟩
  have hp (a b : ℕ) : (g ^ a) x = (g ^ b) x ↔ a ≡ b [MOD n] := by
    simpa only [Finset.card_univ, hn] using
      (hcycle.pow_apply_eq_pow_apply (Finset.mem_univ x) (m := a) (n := b))
  let e := fun i : Fin n => (g ^ i.val) x
  have inj : Function.Injective e := by
    intro i j he
    exact Fin.ext (((hp i.val j.val).mp he).eq_of_lt_of_lt i.isLt j.isLt)
  refine ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨inj, by rw [Fintype.card_fin, hn]⟩), ?_⟩
  intro i
  change (g ^ (i + 1).val) x = g ((g ^ i.val) x)
  rw [← Perm.mul_apply, ← pow_succ', hp, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  exact Nat.mod_modEq _ _

/-- Euler tour for Lemma 2. Its indices give each edge exactly once and the
end of each edge is the start of the following edge, cyclically. -/
theorem tour [Fintype E] {n : ℕ} [NeZero n] (hn : Fintype.card E = n)
    (src dst : E → V) (f : Perm E) (hf : ∀ e, src (f e) = dst e) (part : E → I)
    (hc : ∀ x y, part x = part y → f.SameCycle x y) (hH : Joined dst part) :
    ∃ enum : Fin n ≃ E, ∀ i, src (enum (i + 1)) = dst (enum i) := by
  obtain ⟨g, hg, hcycle⟩ := singleCycle src dst f hf part hc hH
  obtain ⟨enum, henum⟩ := enumerate hn g hcycle
  exact ⟨enum, fun i => by rw [henum, hg]⟩

#print axioms tour

end DBTour
