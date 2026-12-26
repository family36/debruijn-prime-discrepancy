import Tour
import Mathlib.Data.Fintype.Sigma

/-!
# Expanding each state of a permutation into a nonempty finite word

Each letter gives one edge occurrence. Moving across the last letter of a
word enters the first letter of the successor state. Two letter occurrences
are in the same cycle precisely when their states are in the same cycle.
-/

namespace DBTour
open Equiv Equiv.Perm

variable {I V : Type*} (L : I → ℕ) [∀ i, NeZero (L i)] (f : Perm I)

/-- Occurrences in the variable-length output words. -/
abbrev Occ (L : I → ℕ) := Σ i, Fin (L i)

/-- The first occurrence in a state. -/
def start (i : I) : Occ L := ⟨i, 0⟩

/-- The last occurrence in a state. It may also be the first. -/
def finish (i : I) : Occ L :=
  ⟨i, ⟨L i - 1, Nat.sub_lt (NeZero.pos _) (by decide)⟩⟩

def forward : Occ L → Occ L
  | ⟨i, j⟩ => if h : j.val + 1 < L i then ⟨i, ⟨j.val + 1, h⟩⟩ else start L (f i)

def backward : Occ L → Occ L
  | ⟨i, j⟩ => if _h : j.val = 0 then finish L (f.symm i)
    else ⟨i, ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩⟩

theorem forward_finish (i : I) : forward L f (finish L i) = start L (f i) := by
  have h : ¬L i - 1 + 1 < L i := by omega
  simp [finish, forward, h]

theorem backward_start (i : I) : backward L f (start L i) = finish L (f.symm i) := by
  simp [start, backward]

/-- The permutation acting on individual letter occurrences. -/
def expand : Perm (Occ L) where
  toFun := forward L f
  invFun := backward L f
  left_inv := by
    rintro ⟨i, j⟩
    rw [forward]
    split
    · simp only [backward, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    · rw [backward_start, symm_apply_apply]
      unfold finish
      congr 1
      apply Fin.ext
      simp only
      omega
  right_inv := by
    rintro ⟨i, j⟩
    rw [backward]
    split
    · rw [forward_finish, apply_symm_apply]
      unfold start
      congr 1
      apply Fin.ext
      simp only [Fin.val_zero]
      omega
    · have hlt : j.val - 1 + 1 < L i := by omega
      simp only [forward, hlt, ↓reduceDIte]
      congr 1
      apply Fin.ext
      simp only
      omega

theorem expand_inside (i : I) (j : Fin (L i)) (h : j.val + 1 < L i) :
    expand L f ⟨i, j⟩ = ⟨i, ⟨j.val + 1, h⟩⟩ := by
  exact dite_eq_left h

theorem expand_finish (i : I) : expand L f (finish L i) = start L (f i) :=
  forward_finish L f i

/-- Every occurrence in one output word lies in the cycle of its first one. -/
theorem start_sameCycle (i : I) (j : Fin (L i)) :
    (expand L f).SameCycle (start L i) ⟨i, j⟩ := by
  obtain ⟨k, hk⟩ := j
  induction k with
  | zero => exact SameCycle.rfl
  | succ k ih =>
    have h := (ih (Nat.lt_of_succ_lt hk)).apply_right
    rw [expand_inside L f i _ hk] at h
    exact h

theorem start_step (i : I) :
    (expand L f).SameCycle (start L i) (start L (f i)) := by
  rw [← expand_finish L f i]
  exact (start_sameCycle L f i _).apply_right

theorem project_step (x : Occ L) :
    f.SameCycle x.1 (expand L f x).1 := by
  obtain ⟨i, j⟩ := x
  change f.SameCycle i (forward L f ⟨i, j⟩).1
  rw [forward]
  split
  · exact SameCycle.rfl
  · exact (SameCycle.refl _ _).apply_right

/-- Projecting the expanded walk to states preserves the complete partition
into cycles, even when different states have different output lengths. -/
theorem expand_sameCycle [Fintype I] (x y : Occ L) :
    (expand L f).SameCycle x y ↔ f.SameCycle x.1 y.1 := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact SameCycle.rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (project_step L f _)
  · intro h
    have lift : (expand L f).SameCycle (start L x.1) (start L y.1) := by
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [← hn]
      clear hn
      induction n with
      | zero => exact SameCycle.rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        exact ih.trans (start_step L f _)
    exact ((start_sameCycle L f x.1 x.2).symm.trans lift).trans (start_sameCycle L f y.1 y.2)

#print axioms expand_sameCycle
end DBTour
