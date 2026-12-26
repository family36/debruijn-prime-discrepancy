import Goal
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-! Lemma 1. Balanced words of any positive length.
Closed prefix indices include both endpoints 0 and n. -/

namespace DBGoal

variable {n p : ℕ} [NeZero n] (w : Fin n → Fin p)

/-- Equal counts on a full turn. -/
def Balanced : Prop := ∀ a b, count w 0 a n = count w 0 b n

def prefixGap (a b : Fin p) (t : ℕ) : ℤ := (count w 0 a t : ℤ) - count w 0 b t

variable {w} (h : Balanced w) (a b : Fin p)

include h in
theorem prefix_mod (t : ℕ) (ht : t ≤ n) :
    prefixGap w a b (Fin.ofNat n t).val = prefixGap w a b t := by
  rcases ht.eq_or_lt with rfl | hlt
  · rw [Fin.ofNat_self, Fin.val_zero]
    simp [prefixGap, h a b, count]
  · rw [show (Fin.ofNat n t).val = t from Nat.mod_eq_of_lt hlt]

include h in
theorem prefix_tracks : Tracks w a b (fun i => prefixGap w a b i.val) := by
  intro i
  have wrap := prefix_mod h a b (i.val+1) i.isLt
  have hs := advance_one (0 : Fin n) i.val
  rw [zero_add, zero_add, Fin.ofNat_val_eq_self] at hs
  rw [hs] at wrap
  dsimp
  rw [wrap]
  unfold prefixGap
  rw [count, count, zero_add, Fin.ofNat_val_eq_self]
  unfold unit
  split <;> split <;> omega

include h in
/-- Exact equality of the two sets of differences. Even when the endpoints
coincide modulo n, the interval length belongs to {1,…,n}: it is then n. -/
theorem interval_iff_prefix (d : ℤ) :
    (∃ i l : Fin n, (count w i a (l.val+1) : ℤ) - count w i b (l.val+1) = d) ↔
    ∃ s t : Fin (n+1), prefixGap w a b t.val - prefixGap w a b s.val = d := by
  constructor
  · rintro ⟨i, l, rfl⟩
    exact ⟨i.castSucc, (i + Fin.ofNat n (l.val+1)).castSucc,
      (telescope (prefix_tracks h a b) i (l.val+1)).symm⟩
  · rintro ⟨s, t, rfl⟩
    let i := Fin.ofNat n s.val
    let j := Fin.ofNat n t.val
    let l := j - i - 1
    have hend : i + Fin.ofNat n (l.val+1) = j := by
      rw [advance_one, Fin.ofNat_val_eq_self, add_assoc]
      unfold l
      rw [sub_add_cancel, add_sub_cancel]
    refine ⟨i, l, ?_⟩
    rw [telescope (prefix_tracks h a b), hend]
    exact congrArg₂ (· - ·) (prefix_mod h a b t.val (Nat.le_of_lt_succ t.isLt))
      (prefix_mod h a b s.val (Nat.le_of_lt_succ s.isLt))

/-- Width of all prefix values of the ordered pair (a,b), including both endpoints. -/
def prefixWidth (v : Fin n → Fin p) (x y : Fin p) : ℤ :=
  let f := fun t : Fin (n+1) => prefixGap v x y t.val
  let S := Finset.univ.image f
  let hS : S.Nonempty := Finset.univ_nonempty.image f
  S.max' hS - S.min' hS

theorem prefixWidth_le_iff (k : ℤ) :
    prefixWidth w a b ≤ k ↔
    ∀ s t : Fin (n+1), prefixGap w a b t.val - prefixGap w a b s.val ≤ k := by
  let f := fun t : Fin (n+1) => prefixGap w a b t.val
  let S := Finset.univ.image f
  have hS : S.Nonempty := Finset.univ_nonempty.image f
  change S.max' hS - S.min' hS ≤ k ↔ ∀ s t, f t - f s ≤ k
  constructor
  · intro hw s t
    have hm (x) : f x ∈ S := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    have := S.le_max' (f t) (hm t)
    have := S.min'_le (f s) (hm s)
    omega
  · intro hw
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (S.max'_mem hS)
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (S.min'_mem hS)
    rw [← ht, ← hs]
    exact hw s t

include h in
/-- Lemma 1 in upper-bound form, for every k. -/
theorem atMost_iff_prefix (k : ℕ) :
    AtMost w k ↔ ∀ x y : Fin p, x ≠ y → prefixWidth w x y ≤ (k : ℤ) := by
  constructor
  · intro hu x y _
    rw [prefixWidth_le_iff]
    intro s t
    obtain ⟨i, l, he⟩ := (interval_iff_prefix h x y _).mpr ⟨s, t, rfl⟩
    have := hu i l x y
    omega
  · intro hu i l x y
    by_cases hxy : x = y
    · subst y
      exact Nat.le_add_right _ _
    obtain ⟨s, t, he⟩ := (interval_iff_prefix h x y _).mp ⟨i, l, rfl⟩
    have := (prefixWidth_le_iff x y _).mp (hu x y hxy) s t
    omega

#print axioms interval_iff_prefix
#print axioms atMost_iff_prefix

end DBGoal
