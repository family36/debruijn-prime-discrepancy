import Growth
import Orbits

/-! Lemma 8 for the actual orbit labels of Lemma 5. -/

namespace Growth
variable {p : ℕ} [Fact p.Prime]

/-- The proof needs no separate 4m ≤ p hypothesis. The existence of a
duplicate-free prefix of length 4m itself entails this inequality. -/
theorem lemma8 (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (h23 : p ≠ 23) (h31 : p ≠ 31) (h : (3 : ZMod p) ≠ 0)
    (hstar : ∀ i < (p - 1) / orderOf (3 : ZMod p), 16*i < (i+1)*orderOf (3 : ZMod p)) :
    ExistsPrefix (DBOrbits.cls h) ((p - 1) / orderOf (3 : ZMod p)) := by
  apply prefix_of_labels (constants_prime h2 h3 h5 h23 h31) _
    (DBOrbits.cls_surjective h) (DBOrbits.card_label h) _ hstar
  intro u n
  exact ((DBOrbits.cls_eq_iff h u _).mpr ⟨n,rfl⟩).symm

/-- Case III needs only the two numerical conditions specified there. -/
theorem caseIII_prefix (hp : 73 < p) (hl : 16 ≤ orderOf (3 : ZMod p)) :
    ExistsPrefix (DBOrbits.cls (DBOrbits.three_ne_zero (p := p) (by omega)))
      ((p - 1) / orderOf (3 : ZMod p)) :=
  lemma8 (by omega) (by omega) (by omega) (by omega) (by omega) _
    (fun i _ => star_of_sixteen hl i)

#print axioms lemma8
#print axioms caseIII_prefix

end Growth
