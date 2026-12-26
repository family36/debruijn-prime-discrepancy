import GrowthJoin
import JoinOrbit
import LiftGraph

/-! Case III. The large-order construction and the concrete lifted-cover proof. -/

namespace DBJoin

variable {p : ℕ} [Fact p.Prime]

/-- For p > 73 of order at least 16, the construction supplies a compatible
family of walks together with the required connectivity and width proofs. -/
theorem caseIII_cover (hp : 73 < p) (hl : 16 ≤ orderOf (3 : ZMod p)) :
    Nonempty (DBAssembly.LiftedCover p) := by
  have h5 : 5 ≤ p := by omega
  have h3 : (3 : ZMod p) ≠ 0 := DBOrbits.three_ne_zero h5
  obtain ⟨d, _, hc⟩ := Growth.caseIII_schedule hp hl h3
  exact ⟨DBLift.cover_of_joined d h5
    (joined_of_inside d h3 (hc _ DBLift.normPos))⟩

/-- Theorem for Case III with only the prime, size and order hypotheses. -/
theorem caseIII_optimal (hp : 73 < p) (hl : 16 ≤ orderOf (3 : ZMod p)) :
    DBGoal.Optimal p := by
  obtain ⟨cover⟩ := caseIII_cover hp hl
  exact DBAssembly.optimal_of_liftedCover (by omega) cover

#print axioms caseIII_cover
#print axioms caseIII_optimal

end DBJoin
