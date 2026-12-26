import GrowthJoin
import JoinOrbit

/-! Case III up through connectivity of the lifted graph in Section 5. -/

namespace Growth

theorem caseIII_joined {p : ℕ} [Fact p.Prime]
    (hp : 73 < p) (hl : 16 ≤ orderOf (3 : ZMod p)) (h3 : (3 : ZMod p) ≠ 0) :
    ∃ d : Equiv.Perm (ZMod p), DBOrbits.centerNat d p = 0 ∧
      DBTour.Joined (fun e : DBEdges.Edge d =>
        ((DBEdges.prev e, DBEdges.current e), DBLift.pos e)) (DBJoin.part d h3) := by
  obtain ⟨d, hc, hconn⟩ := caseIII_schedule hp hl h3
  exact ⟨d, hc, DBJoin.joined_of_inside d h3 (hconn _ DBLift.normPos)⟩

#print axioms caseIII_joined

end Growth
