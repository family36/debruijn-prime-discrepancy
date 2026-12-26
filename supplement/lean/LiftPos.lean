import Edges

/-! Canonical representatives of the lifted positions, anchored at symbol zero. -/
namespace DBLift

variable {p : ℕ} [Fact p.Prime] {d : Equiv.Perm (ZMod p)}

def normPos (x : ZMod p → ℤ) := fun a => x a - x 0

/-- Position just after writing the centre of the window. -/
def pos (e : DBEdges.Edge d) : ZMod p → ℤ :=
  normPos (DBWidth.pos d e.1.1 ((DBEdges.word d e.1).take (e.2.val + 1)))

end DBLift
