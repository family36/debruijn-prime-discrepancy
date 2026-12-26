import JoinOrbit
import LiftGraph
import CertLogic

/-!
# Soundness of the finite certificates for the exceptional primes

The checked rows witness concrete joins between orbits.  An element points
to a representative through a power of 3. Each row attaches its target
representative to an earlier one, so all classes are reached from row zero.
-/

namespace DBCert
open DBOrbits DBJoin

noncomputable section

variable {p : ℕ} [Fact p.Prime] {z : Tables}

/-- A left inverse on the field gives a bijection of its finite carrier. -/
def Valid.schedule (h : Valid p z) : Equiv.Perm (ZMod p) :=
  Equiv.ofBijective (fun x : ZMod p => d p z x.val)
    ⟨h.leftInv.injective, Finite.surjective_of_injective h.leftInv.injective⟩

theorem Valid.read_d (h : Valid p z) {i : ℕ} (hi : i < p) :
    calendar h.schedule i = d p z i := by
  change d p z (i : ZMod p).val = _
  rw [ZMod.val_natCast_of_lt hi]

theorem Valid.read_c (h : Valid p z) {i : ℕ} (hi : i ≤ p) :
    centerNat h.schedule i = c p z i := by
  induction i with
  | zero => exact h.c0.symm
  | succ n ih =>
    rw [centerNat, ih (by omega), h.step n hi]
    exact congrArg (fun y => 3 * c p z n - 2 * y) (h.read_d hi)

/-- Only rows named in the table supply graph edges. -/
def times (z : Tables) : Set ℕ := {t | ∃ i < z.m, t = z.t i}

/-- Recover the four-letter pattern from the equations on the table entries.
    Injectivity of the permutation ensures that its parameter is nonzero. -/
private theorem match_of_rows (hp : 5 ≤ p) (w : Equiv.Perm (ZMod p)) (t : ℕ)
    (ht : t + 3 < p)
    (h2' : calendar w (t+2) = calendar w (t+1) +
      2 * (calendar w t - calendar w (t+1)))
    (h3' : calendar w (t+3) = calendar w (t+1) +
      2/3 * (calendar w t - calendar w (t+1))) :
    MatchAt p (calendar w) t (calendar w (t+1)) (calendar w t) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt (n := p) (a := 2) (by omega)
    rw [Nat.cast_ofNat] at h
    intro e
    rw [e, ZMod.val_zero] at h
    omega
  have h3 := three_ne_zero hp
  let a := (calendar w t - calendar w (t+1)) / 3
  have ha : a ≠ 0 := by
    refine div_ne_zero (sub_ne_zero.mpr ?_) h3
    intro e
    have he := congrArg ZMod.val (w.injective e)
    rw [ZMod.val_natCast_of_lt (by omega : t < p),
      ZMod.val_natCast_of_lt (by omega : t+1 < p)] at he
    omega
  have e0 : calendar w t = calendar w (t+1) + 3 * a := by
    unfold a
    field_simp [h3]
    ring
  have e2 : calendar w (t+2) = calendar w (t+1) + 6 * a := by
    rw [h2']
    unfold a
    field_simp [h3]
    ring
  have e3 : calendar w (t+3) = calendar w (t+1) + 2 * a := by
    rw [h3']
    unfold a
    ring
  exact e0.symm ▸ pattern_match _ _ p (calendar w) t ht h2 h3 ha e0 rfl e2 e3

theorem Valid.matches (h : Valid p z) (hp : 5 ≤ p) :
    ∀ t ∈ times z, MatchAt p (calendar h.schedule) t
      (h.schedule (↑(t+1 : ℕ))) (h.schedule t) := by
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨ht, h2, h3⟩ := h.pattern i hi
  apply match_of_rows hp _ _ ht
  · rw [h.read_d (by omega : z.t i + 2 < p), h.read_d (by omega : z.t i + 1 < p),
      h.read_d (by omega : z.t i < p)]
    exact h2
  · rw [h.read_d ht, h.read_d (by omega : z.t i + 1 < p), h.read_d (by omega : z.t i < p)]
    exact h3

/-- Every representative is attached to an earlier row. Coverage by powers
    of 3 then gives connectivity for every class, including the zero class. -/
theorem Valid.connected (h : Valid p z) (hp : 5 ≤ p) :
    Connected (certEdges (calendar h.schedule) (centerNat h.schedule)
      (cls (three_ne_zero hp)) (times z)) := by
  let h3 := three_ne_zero hp
  let C := cls h3
  let E := certEdges (calendar h.schedule) (centerNat h.schedule) C (times z)
  let root := C (R p z 0)
  have label (x : ZMod p) : C (R p z (z.j x.val)) = C x :=
    (cls_eq_iff h3 _ _).mpr ⟨z.e x.val, (h.cover x).2⟩
  have reach (i : ℕ) (hi : i ≤ z.m) :
      Relation.EqvGen E root (C (R p z i)) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero => exact .refl _
      | succ i =>
        let x := d p z (z.t i + 1) - c p z (z.t i)
        have hx : z.j x.val ≤ i := h.earlier i hi
        have prev := ih (z.j x.val) (Nat.lt_succ_of_le hx) (by omega)
        rw [label x] at prev
        have ht : z.t i + 3 < p := (h.pattern i hi).1
        refine .trans _ _ _ prev (.rel _ _ ⟨z.t i, ⟨i, hi, rfl⟩, ?_, ?_⟩)
        · rw [h.read_d (by omega : z.t i + 1 < p), h.read_c (by omega : z.t i ≤ p)]
        · rw [h.read_d (by omega : z.t i < p), h.read_c ht.le, R]
  have full (j : Label h3) : Relation.EqvGen E root j := by
    obtain ⟨x, rfl⟩ := cls_surjective h3 j
    have hpath := reach _ (h.cover x).1
    rwa [label x] at hpath
  intro i j
  exact .trans _ _ _ (.symm _ _ (full i)) (full j)

/-- Validated tables alone, with no remaining hypothesis on the graph. -/
theorem optimal_of_valid (hp : 5 ≤ p) (h : Valid p z) : DBGoal.Optimal p := by
  have hc : centerNat h.schedule p = 0 := (h.read_c le_rfl).trans h.cp
  exact DBLift.optimal_of_joined h.schedule hp
    (certificate_joined h.schedule hp hc (times z) (h.matches hp) (h.connected hp))

/-- Boolean verification suffices under the separate size and primality hypotheses. -/
theorem optimal_of_check (hp : 5 ≤ p) (h : check p z = true) : DBGoal.Optimal p :=
  optimal_of_valid hp (check_sound hp h)

#print axioms Valid.connected
#print axioms optimal_of_valid
#print axioms optimal_of_check

end
end DBCert
