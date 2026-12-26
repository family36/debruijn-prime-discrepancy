import EdgeStep
import Ratios

/-! Inside a word the edge windows overlap by definition. At a junction,
the old word ends where the new one starts, including the one-letter case. -/
namespace DBEdges

variable {p : ℕ} [Fact p.Prime] (d : Equiv.Perm (ZMod p)) (hp : 5 ≤ p)

theorem current_start (s : State p) :
    current (d := d) ⟨s, 0⟩ = s.2 := by
  have aux (x a : ZMod p) (h : 0 < (DBWidth.word x a).length) :
      (DBWidth.word x a)[0]'h = a := by
    unfold DBWidth.word at *
    split at * <;> simp [DBWidth.block, DBWidth.R]
  exact aux (d s.1) s.2 (NeZero.pos (word d s).length)

include hp in
theorem current_last (s : State p) (j : Fin (word d s).length)
    (h : ¬j.val + 1 < (word d s).length) :
    current (d := d) ⟨s, j⟩ = 3 * s.2 - 2 * d s.1 := by
  have hR : DBWidth.R p p = 1 := DBRatios.R_end hp
  have aux (x a : ZMod p) (k : ℕ) (hk : k < (DBWidth.word x a).length)
      (he : ¬ k + 1 < (DBWidth.word x a).length) :
      (DBWidth.word x a)[k]'hk = 3 * a - 2 * x := by
    by_cases eq : a = x
    · subst x
      simp only [DBWidth.word, ite_true, List.length_singleton] at hk he ⊢
      have : k = 0 := by omega
      subst k
      simp
      ring
    · simp only [DBWidth.word, ite_eq_right eq, DBWidth.block, List.length_ofFn,
        List.getElem_ofFn] at hk he ⊢
      have : k = p := by omega
      rw [this, hR]
      ring
  exact aux (d s.1) s.2 j.val j.isLt h

theorem prev_f (e : Edge d) : prev (f d hp e) = current e := by
  obtain ⟨s, j⟩ := e
  by_cases h : j.val + 1 < (word d s).length
  · rw [f_inside d hp s j h]
    simp [prev, current]
  · rw [f_last d hp s j h, current_last d hp s j h]
    simp [prev, DBOrbits.phi]

theorem current_f (e : Edge d) : current (f d hp e) = nextLetter e := by
  obtain ⟨s, j⟩ := e
  by_cases h : j.val + 1 < (word d s).length
  · rw [f_inside d hp s j h]
    simp [current, nextLetter, h]
  · rw [f_last d hp s j h, current_start]
    simp [nextLetter, h, DBOrbits.phi]

#print axioms prev_f
#print axioms current_f

end DBEdges