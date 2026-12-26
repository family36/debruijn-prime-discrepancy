import Assembly
import EdgeStepProof
import EdgesProof
import LiftPosProof

/-!
# The lifted graph of the expanded cycles

Vertices record the ordered pair and the representative of the position anchored at
zero. This makes vertex equality ordinary equality. Connectivity at these sources
is sufficient because the successor permutation preserves each walk index.
-/

namespace DBLift

open DBEdges

noncomputable section

/-- Reindex edge occurrences by the inverse successor to change the endpoint
used to witness a shared vertex. -/
theorem joined_at_targets {E V I : Type*} (source : E → V) (succ : Equiv.Perm E)
    (index : E → I) (hi : ∀ e, index (succ e) = index e)
    (h : DBTour.Joined source index) :
    DBTour.Joined (fun e => source (succ e)) index := by
  intro i j
  refine Relation.ReflTransGen.mono ?_ i j (h i j)
  rintro a b ⟨x, y, hx, hy, hxy⟩
  refine ⟨succ.symm x, succ.symm y, ?_, ?_, ?_⟩
  · rw [← hi (succ.symm x), succ.apply_symm_apply, hx]
  · rw [← hi (succ.symm y), succ.apply_symm_apply, hy]
  · simpa only [succ.apply_symm_apply] using hxy

abbrev Vertex (p : ℕ) := (ZMod p × ZMod p) × (ZMod p → ℤ)

variable {p : ℕ} [Fact p.Prime]

def src {d : Equiv.Perm (ZMod p)} (e : Edge d) : Vertex p :=
  ((prev e, current e), pos e)

variable (d : Equiv.Perm (ZMod p)) (hp : 5 ≤ p)

/-- Each edge emits its next letter. The bijection with `Fin p` transports all
three letters and the coordinate indices by the same alphabet relabeling. -/
def graph : DBGoal.Lifted p (Edge d) (Vertex p) := by
  let s : ZMod p ≃ Fin p := (ZMod.finEquiv p).toEquiv.symm
  refine {
    src := src
    dst := fun e => src (f d hp e)
    label := (Equiv.ofBijective _ (label_bijective d hp)).trans (s.prodCongr (s.prodCongr s))
    pair := fun v => (s v.1.1, s v.1.2)
    pos := fun v a => v.2 (s.symm a)
    m := fun a b => DBWidth.lower d (s.symm a) (s.symm b)
    first := fun _ => rfl
    last := ?_
    step := ?_
    width := fun e a b _ => width d hp e (s.symm a) (s.symm b)
  }
  · intro e
    change (s (prev (f d hp e)), s (current (f d hp e))) = (s (current e), s (nextLetter e))
    rw [prev_f d hp, current_f d hp]
  · intro e
    obtain ⟨k, hk⟩ := step d hp e
    refine ⟨k, fun a => ?_⟩
    change pos (f d hp e) (s.symm a) =
      pos e (s.symm a) + DBGoal.unit (s (nextLetter e)) a + k
    simp only [hk, DBGoal.unit, s.eq_symm_apply]

/-- The family is indexed by the original state cycles. A shared source
provides a shared target after reversing the compatible successor. -/
def cover_of_joined (h : DBTour.Joined (src (d := d)) (part d hp)) :
    DBAssembly.LiftedCover p where
  Edge := Edge d
  Vertex := Vertex p
  Part := DBOrbits.Cycles d (DBOrbits.three_ne_zero hp)
  graph := graph d hp
  next := f d hp
  follows := fun _ => rfl
  part := part d hp
  sameCycle := fun x y => (part_eq_iff d hp x y).mp
  joined := joined_at_targets src (f d hp) (part d hp) (part_f d hp) h

/-- Conditional only on connectivity for the chosen ordering of the symbols. -/
theorem optimal_of_joined (h : DBTour.Joined (src (d := d)) (part d hp)) :
    DBGoal.Optimal p :=
  DBAssembly.optimal_of_liftedCover (by omega) (cover_of_joined d hp h)

#print axioms graph
#print axioms optimal_of_joined

end
end DBLift
