import Edges
import Orbits
import TourFamily

/-! Section 3. Index each window by its centre in an expanded state cycle. -/
namespace DBEdges

variable {p : ℕ} [Fact p.Prime] (d : Equiv.Perm (ZMod p)) (hp : 5 ≤ p)

instance word_length_ne (s : State p) : NeZero (word d s).length := by
  constructor
  unfold word DBWidth.word
  split <;> simp [DBWidth.block]

noncomputable def f : Equiv.Perm (Edge d) :=
  DBTour.expand (fun s => (word d s).length) (DBOrbits.phi d (DBOrbits.three_ne_zero hp))

def part (e : Edge d) : DBOrbits.Cycles d (DBOrbits.three_ne_zero hp) :=
  Quotient.mk _ e.1

theorem f_inside (s : State p) (j : Fin (word d s).length)
    (h : j.val + 1 < (word d s).length) :
    f d hp ⟨s, j⟩ = ⟨s, ⟨j.val + 1, h⟩⟩ :=
  DBTour.expand_inside (fun a => (word d a).length) _ s j h

theorem f_last (s : State p) (j : Fin (word d s).length)
    (h : ¬ j.val + 1 < (word d s).length) :
    f d hp ⟨s, j⟩ = ⟨DBOrbits.phi d (DBOrbits.three_ne_zero hp) s, 0⟩ := by
  unfold f
  change DBTour.forward (fun a => (word d a).length) (DBOrbits.phi d (DBOrbits.three_ne_zero hp)) ⟨s, j⟩ = _
  rw [DBTour.forward, dite_eq_right h]
  rfl

theorem sameCycle_iff (x y : Edge d) :
    (f d hp).SameCycle x y ↔
    (DBOrbits.phi d (DBOrbits.three_ne_zero hp)).SameCycle x.1 y.1 :=
  DBTour.expand_sameCycle (fun a => (word d a).length) _ x y

theorem part_eq_iff (x y : Edge d) : part d hp x = part d hp y ↔ (f d hp).SameCycle x y := by
  rw [sameCycle_iff]
  unfold part
  exact ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem part_f (e : Edge d) : part d hp (f d hp e) = part d hp e :=
  (part_eq_iff d hp _ _).mpr Equiv.Perm.SameCycle.rfl.apply_left

theorem part_surjective : Function.Surjective (part d hp) := by
  intro q
  obtain ⟨s, rfl⟩ := Quotient.exists_rep q
  exact ⟨⟨s, 0⟩, rfl⟩

#print axioms sameCycle_iff
#print axioms part_eq_iff
#print axioms part_f
#print axioms part_surjective

end DBEdges