import LiftPos
import EdgeStep

/-! Width and increments at the actual letter occurrences used by the Euler tour. -/

namespace DBLift

open DBEdges

variable {p : ℕ} [Fact p.Prime] (d : Equiv.Perm (ZMod p)) (hp : 5 ≤ p)

include hp

theorem width (e : Edge d) (a b : ZMod p) :
    DBWidth.lower d a b ≤ pos e a - pos e b ∧
      pos e a - pos e b ≤ DBWidth.lower d a b + 3 := by
  have hs : DBWidth.Step (d e.1.1) (word d e.1) := DBWidth.word_step hp _ _
  unfold pos normPos DBWidth.lower
  rcases lt_trichotomy (DBWidth.rank d a) (DBWidth.rank d b) with h | h | h
  · have w := DBWidth.step_width d hs (e.2.val + 1) h
    unfold DBWidth.diff at w
    rw [ite_eq_left h]
    omega
  · have eab := d.symm.injective (ZMod.val_injective p h)
    subst b
    simp
  · have w := DBWidth.step_width d hs (e.2.val + 1) h
    unfold DBWidth.diff at w
    rw [ite_eq_right h.not_gt]
    omega

private def raw {d : Equiv.Perm (ZMod p)} (e : Edge d) : ZMod p → ℤ :=
  DBWidth.pos d e.1.1 ((word d e.1).take (e.2.val + 1))

omit hp in
private theorem first_letter (s : State p) (h : 0 < (word d s).length) :
    (word d s)[0]'h = s.2 := by
  unfold word DBWidth.word at *
  split <;> simp [DBWidth.block, DBWidth.R]

private theorem raw_step (e : Edge d) :
    ∃ k : ℤ, ∀ a, raw (f d hp e) a = raw e a + (if nextLetter e = a then 1 else 0) + k := by
  rcases e with ⟨s,j⟩
  by_cases h : j.val + 1 < (word d s).length
  · rw [f_inside d hp s j h]
    refine ⟨0, fun a => ?_⟩
    simp only [raw, nextLetter, h, ↓reduceDIte, add_zero]
    exact DBWidth.pos_next_letter d s.1 (word d s) (j.val + 1) h a
  · rw [f_last d hp s j h]
    have hj : j.val + 1 = (word d s).length := by omega
    have hs : DBWidth.Step (d s.1) (word d s) := DBWidth.word_step hp _ _
    obtain ⟨k,hk⟩ := DBWidth.step_pos d hs
    refine ⟨-k, fun a => ?_⟩
    let u := DBOrbits.phi d (DBOrbits.three_ne_zero hp) s
    have hu : 0 < (word d u).length := NeZero.pos _
    have hx := DBWidth.pos_next_letter d u.1 (word d u) 0 hu a
    rw [first_letter, List.take_zero] at hx
    simp only [raw, nextLetter, h, ↓reduceDIte, Fin.val_zero]
    rw [hj, List.take_length, hk a]
    change DBWidth.pos d u.1 ((word d u).take (0 + 1)) a =
      DBWidth.pos d u.1 [] a + k + (if u.2 = a then 1 else 0) + -k
    rw [hx]
    omega

/-- The same additive constant works for every coordinate, even at a block
boundary and across the clock reset. -/
theorem step (e : Edge d) :
    ∃ k : ℤ, ∀ a, pos (f d hp e) a = pos e a + (if nextLetter e = a then 1 else 0) + k := by
  obtain ⟨k, hk⟩ := raw_step d hp e
  refine ⟨k + raw e 0 - raw (f d hp e) 0, fun a => ?_⟩
  change raw (f d hp e) a - raw (f d hp e) 0 =
    raw e a - raw e 0 + (if nextLetter e = a then 1 else 0) + _
  rw [hk a]
  omega

#print axioms width
#print axioms step

end DBLift
