import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Ring

namespace DBOrbits

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

/-- The forward affine walk of Section 3, with the inverse obtained by first
decrementing the clock. No permutation hypothesis on the schedule is needed. -/
def phi (d : ZMod p → ZMod p) (h3 : (3 : ZMod p) ≠ 0) :
    Equiv.Perm (ZMod p × ZMod p) where
  toFun x := (x.1 + 1, 3 * x.2 - 2 * d x.1)
  invFun x := (x.1 - 1, (3 : ZMod p)⁻¹ * (x.2 + 2 * d (x.1 - 1)))
  left_inv := by
    intro x
    simp [inv_mul_cancel_left₀ h3]
  right_inv := by
    intro x
    simp [mul_inv_cancel_left₀ h3]

/-- Center the letter coordinate using the closed affine recurrence. -/
def offset (c : ZMod p → ZMod p) (x : ZMod p × ZMod p) : ZMod p :=
  x.2 - c x.1

variable (d c : ZMod p → ZMod p) (h3 : (3 : ZMod p) ≠ 0)

theorem iterate (hc : ∀ t, c (t + 1) = 3 * c t - 2 * d t)
    (x : ZMod p × ZMod p) (n : ℕ) :
    ((phi d h3 ^ n) x).1 = x.1 + n ∧
    offset c ((phi d h3 ^ n) x) = 3 ^ n * offset c x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have one_step (z : ZMod p × ZMod p) :
        offset c (phi d h3 z) = 3 * offset c z := by
      change 3 * z.2 - 2 * d z.1 - c (z.1 + 1) = 3 * (z.2 - c z.1)
      rw [hc]
      ring
    constructor
    · change ((phi d h3 ^ n) x).1 + 1 = _
      rw [ih.1, Nat.cast_succ, add_assoc]
    · rw [one_step, ih.2, pow_succ', mul_assoc]

include h3 in
/-- Advancing p-1 steps does not change the centered coordinate and moves
the clock backwards by one. This gives a direct witness for the CRT step. -/
theorem synchronize (t t' : ZMod p) (n : ℕ) :
    ∃ s : ℕ, t + s = t' ∧ (3 : ZMod p) ^ s = 3 ^ n := by
  refine ⟨n + (p - 1) * (t + n - t').val, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.out.one_le, Nat.cast_one,
      ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring
  · rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one h3, one_pow, mul_one]

/-- Zero is a separate label. All other labels are cosets of ⟨3⟩ in the unit group. -/
abbrev Label (h : (3 : ZMod p) ≠ 0) :=
  Option ((ZMod p)ˣ ⧸ Subgroup.zpowers (Units.mk0 3 h))

def cls (a : ZMod p) : Label h3 :=
  if h : a = 0 then none else some (QuotientGroup.mk (Units.mk0 a h))

theorem cls_eq_iff (a b : ZMod p) :
    cls h3 a = cls h3 b ↔ ∃ n : ℕ, b = 3 ^ n * a := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0 <;> simp [cls, hb]
  by_cases hb : b = 0
  · subst b
    simp [cls, ha, pow_ne_zero _ h3]
  simp only [cls, dite_eq_right ha, dite_eq_right hb, Option.some.injEq, QuotientGroup.eq]
  rw [← (isOfFinOrder_of_finite (Units.mk0 3 h3)).mem_powers_iff_mem_zpowers]
  constructor
  · rintro ⟨n, hn⟩
    have h : Units.mk0 a ha * (Units.mk0 3 h3) ^ n = Units.mk0 b hb := by
      exact eq_inv_mul_iff_mul_eq.mp hn
    refine ⟨n, ?_⟩
    simpa [mul_comm] using (congrArg Units.val h.symm)
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply (eq_inv_mul_iff_mul_eq).mpr
    apply Units.ext
    simpa [mul_comm] using hn.symm

theorem sameCycle_iff (hc : ∀ t, c (t + 1) = 3 * c t - 2 * d t)
    (x y : ZMod p × ZMod p) :
    (phi d h3).SameCycle x y ↔ cls h3 (offset c x) = cls h3 (offset c y) := by
  rw [cls_eq_iff]
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨n, (iterate d c h3 hc x n).2⟩
  · rintro ⟨n, hn⟩
    obtain ⟨s, ht, hs⟩ := synchronize h3 x.1 y.1 n
    obtain ⟨hfst, hsnd⟩ := iterate d c h3 hc x s
    rw [ht] at hfst
    rw [hs, ← hn] at hsnd
    unfold offset at hsnd
    rw [hfst] at hsnd
    have he : (phi d h3 ^ s) x = y := Prod.ext hfst (sub_left_inj.mp hsnd)
    rw [← he]
    exact Equiv.Perm.SameCycle.rfl.pow_right

theorem cls_surjective : Function.Surjective (cls h3) := by
  rintro (_ | q)
  · exact ⟨0, by simp [cls]⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨u.val, ?_⟩
  simp [cls, u.ne_zero]

/-- Actual cycles, including every state, represented as a quotient by SameCycle. -/
abbrev Cycles (schedule : ZMod p → ZMod p) (h : (3 : ZMod p) ≠ 0) :=
  Quotient (Equiv.Perm.SameCycle.setoid (phi schedule h))

def cycleEquiv (hc : ∀ t, c (t + 1) = 3 * c t - 2 * d t) :
    Cycles d h3 ≃ Label h3 := by
  refine Equiv.ofBijective
    (Quotient.lift (fun x => cls h3 (offset c x))
      (fun x y h => (sameCycle_iff d c h3 hc x y).mp h)) ?_
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        exact fun h => Quotient.sound ((sameCycle_iff d c h3 hc x y).mpr h)
  · intro q
    obtain ⟨a, rfl⟩ := cls_surjective h3 q
    refine ⟨Quotient.mk _ (0, a + c 0), ?_⟩
    change cls h3 (a + c 0 - c 0) = _
    rw [add_sub_cancel_right]

theorem card_label : Nat.card (Label h3) = (p - 1) / orderOf (3 : ZMod p) + 1 := by
  let u : (ZMod p)ˣ := Units.mk0 3 h3
  have h := (Subgroup.zpowers u).card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_zpowers, Nat.card_eq_fintype_card, ZMod.card_units] at h
  change Nat.card (Option ((ZMod p)ˣ ⧸ Subgroup.zpowers u)) =
    (p - 1) / orderOf (u : ZMod p) + 1
  let _ := Fintype.ofFinite ((ZMod p)ˣ ⧸ Subgroup.zpowers u)
  rw [orderOf_units, h, Nat.mul_div_cancel _ (orderOf_pos u),
    Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

theorem card_cycles (hc : ∀ t, c (t + 1) = 3 * c t - 2 * d t) :
    Nat.card (Cycles d h3) = (p - 1) / orderOf (3 : ZMod p) + 1 :=
  (Nat.card_congr (cycleEquiv d c h3 hc)).trans (card_label h3)

/-- Start with c₀ = 0 and compute the recurrence on natural indices. -/
def centerNat : ℕ → ZMod p
  | 0 => 0
  | n + 1 => 3 * centerNat n - 2 * d n

def center (t : ZMod p) : ZMod p := centerNat d t.val

/-- Formula for the closure condition, with exponents in ℕ. -/
theorem centerNat_eq_sum (n : ℕ) :
    centerNat d n = -2 * ∑ i ∈ Finset.range n, 3 ^ (n - 1 - i) * d i := by
  induction n with
  | zero => simp [centerNat]
  | succ n ih =>
    rw [centerNat, ih, Finset.sum_range_succ]
    have eq : (∑ i ∈ Finset.range n, 3 ^ (n + 1 - 1 - i) * d i) =
        3 * ∑ i ∈ Finset.range n, 3 ^ (n - 1 - i) * d i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show n + 1 - 1 - i = n - 1 - i + 1 by omega, pow_succ', mul_assoc]
    rw [eq, show n + 1 - 1 - n = 0 by omega, pow_zero]
    ring

/-- The last step uses cₚ = 0. All earlier steps use the defining recursion. -/
theorem center_step (hclose : centerNat d p = 0) (t : ZMod p) :
    center d (t + 1) = 3 * center d t - 2 * d t := by
  have h : centerNat d (t.val + 1) = 3 * center d t - 2 * d t := by
    rw [centerNat, ZMod.natCast_zmod_val]
    rfl
  rw [← h]
  have ht : ((t.val + 1 : ℕ) : ZMod p) = t + 1 := by
    rw [Nat.cast_succ, ZMod.natCast_zmod_val]
  unfold center
  rw [← ht]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt (ZMod.val_lt t)) with hl | he
  · rw [ZMod.val_natCast_of_lt hl]
  · change t.val + 1 = p at he
    rw [he, ZMod.natCast_self, ZMod.val_zero, hclose]
    rfl

theorem three_ne_zero (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  have h := ZMod.val_natCast_of_lt (n := p) (a := 3) (by omega)
  rw [Nat.cast_ofNat] at h
  intro e
  rw [e, ZMod.val_zero] at h
  omega

/-- Lemma 5 with precisely the natural-index closure hypothesis. -/
theorem lemma6 (hp5 : 5 ≤ p) (hclose : centerNat d p = 0) :
    (∀ x y : ZMod p × ZMod p,
      (phi d (three_ne_zero hp5)).SameCycle x y ↔
      cls (three_ne_zero hp5) (offset (center d) x) =
      cls (three_ne_zero hp5) (offset (center d) y)) ∧
    Nat.card (Cycles d (three_ne_zero hp5)) = (p - 1) / orderOf (3 : ZMod p) + 1 :=
  ⟨sameCycle_iff d (center d) _ (center_step d hclose),
   card_cycles d (center d) _ (center_step d hclose)⟩

/-- Each nonzero class consists of exactly ℓ field elements. -/
theorem card_fiber (q : Label h3) (hq : q ≠ cls h3 0) :
    Nat.card {x : ZMod p // cls h3 x = q} = orderOf (3 : ZMod p) := by
  obtain ⟨a, rfl⟩ := cls_surjective h3 q
  have ha : a ≠ 0 := fun e => hq (congrArg (cls h3) e)
  let u : (ZMod p)ˣ := Units.mk0 3 h3
  let f : Subgroup.zpowers u → {x : ZMod p // cls h3 x = cls h3 a} :=
    fun z => ⟨z.val.val * a, by
      symm
      apply (cls_eq_iff h3 _ _).mpr
      obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite u).mem_powers_iff_mem_zpowers.mpr z.property
      change u ^ n = z.val at hn
      refine ⟨n, ?_⟩
      rw [← hn, Units.val_pow_eq_pow_val]
      rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y e
      have h : x.val.val * a = y.val.val * a := congrArg Subtype.val e
      exact Subtype.ext (Units.ext (mul_right_cancel₀ ha h))
    · intro b
      obtain ⟨n, hn⟩ := (cls_eq_iff h3 _ _).mp b.property.symm
      refine ⟨⟨u ^ n, (Subgroup.zpowers u).pow_mem (Subgroup.mem_zpowers u) n⟩, ?_⟩
      apply Subtype.ext
      change (↑(u ^ n) : ZMod p) * a = b.val
      rw [Units.val_pow_eq_pow_val]
      exact hn.symm
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_zpowers]
  exact orderOf_units.symm

theorem zero_fiber (x : ZMod p) : cls h3 x = cls h3 0 ↔ x = 0 := by
  rw [eq_comm, cls_eq_iff]
  simp

/-- The class of the cycle through x can be computed without choosing any
canonical orbit representative. -/
theorem cycleEquiv_apply (hc : ∀ t, c (t + 1) = 3 * c t - 2 * d t)
    (x : ZMod p × ZMod p) :
    cycleEquiv d c h3 hc (Quotient.mk _ x) = cls h3 (offset c x) := rfl

/-- Extending the schedule after its first n values leaves cₙ unchanged. -/
theorem centerNat_congr (e : ZMod p → ZMod p) (n : ℕ)
    (he : ∀ i : ℕ, i < n → d i = e i) :
    centerNat d n = centerNat e n := by
  rw [centerNat_eq_sum, centerNat_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [he i (Finset.mem_range.mp hi)]

theorem closure_iff (hp5 : 5 ≤ p) :
    centerNat d p = 0 ↔ (∑ i ∈ Finset.range p, 3 ^ (p - 1 - i) * d i) = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt (n := p) (a := 2) (by omega)
    rw [Nat.cast_ofNat] at h
    intro e
    rw [e, ZMod.val_zero] at h
    omega
  rw [centerNat_eq_sum, mul_eq_zero, or_iff_right (neg_ne_zero.mpr h2)]

#print axioms centerNat_eq_sum
#print axioms cycleEquiv
#print axioms lemma6
#print axioms card_fiber
#print axioms closure_iff
#print axioms centerNat_congr

end
end DBOrbits