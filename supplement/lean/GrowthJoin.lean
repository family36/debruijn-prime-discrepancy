import GrowthOrbits
import Closure
import Join

/-!
For p > 73 and order ≥ 16, compose the prefix with the closure theorem,
use the resulting permutation to number cyclic states, and transport the
connected edge family to actual common lifted vertices.
-/

namespace Growth
variable {p : ℕ} [Fact p.Prime]

/-- The list order, read as a permutation on the cyclic clock. -/
theorem as_schedule (w : List (ZMod p)) (hw : w.Perm Finset.univ.toList) :
    w.length = p ∧ ∃ d : Equiv.Perm (ZMod p),
      ∀ i : ℕ, i < p → w[i]? = some (d i) := by
  have hl : w.length = p := by
    rw [hw.length_eq, Finset.length_toList, Finset.card_univ, ZMod.card]
  have hn := hw.nodup_iff.mpr (Finset.nodup_toList _)
  let f := fun t : ZMod p => w[t.val]'(by rw [hl]; exact t.val_lt)
  have hinj : Function.Injective f :=
    fun _ _ h => (ZMod.val_injective p) (hn.getElem_inj_iff.mp h)
  refine ⟨hl, Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩, ?_⟩
  intro i hi
  change w[i]? = some (f i)
  unfold f
  rw [List.getElem?_eq_getElem (by omega)]
  simp only [ZMod.val_natCast_of_lt hi]

/-- Agreement on letters gives agreement on centers up to and including p. -/
theorem schedule_center (w : List (ZMod p)) (hw : w.length = p)
    (d : Equiv.Perm (ZMod p)) (hd : ∀ i : ℕ, i < p → w[i]? = some (d i))
    (n : ℕ) (hn : n ≤ p) : center (w.take n) = DBOrbits.centerNat d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < w.length := by omega
    have he := hd n hn
    rw [List.getElem?_eq_getElem hn', Option.some.injEq] at he
    rw [List.take_succ_eq_append_getElem hn', center, List.foldl_append, List.foldl_cons,
      List.foldl_nil, he, DBOrbits.centerNat, ← ih (by omega)]
    rfl

/-- Read a witness from a four-letter sublist at the corresponding natural times. -/
theorem read_pattern (w : List (ZMod p)) (hw : w.length = p)
    (d : Equiv.Perm (ZMod p)) (hd : ∀ i : ℕ, i < p → w[i]? = some (d i))
    (i : ℕ) (hi : 4*i + 3 < p) (u a : ZMod p) (h : Pattern w i u a) :
    let b := DBOrbits.centerNat d (4*i) + u
    d (↑(4*i : ℕ)) = b + 3*a ∧ d (↑(4*i+1 : ℕ)) = b ∧
    d (↑(4*i+2 : ℕ)) = b + 6*a ∧ d (↑(4*i+3 : ℕ)) = b + 2*a := by
  have he := h.2
  rw [schedule_center w hw d hd _ (by omega)] at he
  have hj (j : ℕ) (hl : j < 4) :
      some (d (↑(4*i+j : ℕ))) = (block (DBOrbits.centerNat d (4*i)) u a)[j]? := by
    rw [← he, List.getElem?_take, ite_eq_left hl, List.getElem?_drop, hd _ (by omega)]
  exact ⟨Option.some.inj (hj 0 (by decide)), Option.some.inj (hj 1 (by decide)),
    Option.some.inj (hj 2 (by decide)), Option.some.inj (hj 3 (by decide))⟩

/-- Label of an actual state under the cyclic schedule. -/
abbrev stateCycle (d : Equiv.Perm (ZMod p)) (h3 : (3 : ZMod p) ≠ 0)
    (n : ℕ) (a : ZMod p) : DBOrbits.Cycles d h3 :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid (DBOrbits.phi d h3)) ((n : ZMod p), a)

/-- The entire schedule in Case III, with no hypotheses about the
existence of any classes, patterns, schedule, edges or common vertices. -/
theorem caseIII_schedule (hp : 73 < p) (hl : 16 ≤ orderOf (3 : ZMod p))
    (h3 : (3 : ZMod p) ≠ 0) :
    ∃ d : Equiv.Perm (ZMod p), DBOrbits.centerNat d p = 0 ∧
      ∀ (P : Type) (q : (ZMod p → ℤ) → P), ∀ i j,
        Relation.ReflTransGen (DBJoin.Shares (DBJoin.Inside q p
          (fun n : ℕ => d n) (stateCycle d h3))) i j := by
  have constants : Constants (ZMod p) :=
    constants_prime (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨pref, u, a, hlen, hnd, hsteps, hconn⟩ := caseIII_prefix hp hl
  obtain ⟨suf, hperm, hclose⟩ :=
    DBClosure.complete_large_order (by omega) hl rfl pref hlen hnd
  obtain ⟨hw, d, hd⟩ := as_schedule _ hperm
  have hc : DBOrbits.centerNat d p = 0 := by
    rw [← schedule_center _ hw d hd p le_rfl, List.take_of_length_le hw.le]
    exact hclose
  refine ⟨d,hc,?_⟩
  intro P q
  let e := DBOrbits.cycleEquiv d (DBOrbits.center d) h3 (DBOrbits.center_step d hc)
  have hlabel : ∀ n : ℕ, n < p → ∀ x : ZMod p,
      e (stateCycle d h3 n x) = DBOrbits.cls h3 (x - DBOrbits.centerNat d n) := by
    intro n hn x
    change DBOrbits.cls h3 (x - DBOrbits.centerNat d ((n : ZMod p).val)) = _
    rw [ZMod.val_natCast_of_lt hn]
  apply DBJoin.transport _ e hconn
  rintro _ _ ⟨i, rfl, rfl⟩
  have ht : 4*i.val + 4 ≤ pref.length := by
    have := i.isLt
    omega
  have htime : 4*i.val+3 < p := by rw [List.length_append] at hw; omega
  have hpat := (hsteps i).append suf ht
  obtain ⟨d0,d1,d2,d3⟩ := read_pattern _ hw d hd _ htime _ _ hpat
  exact DBJoin.pattern_join q (by omega) (fun n : ℕ => d n) (DBOrbits.centerNat d)
    (DBOrbits.cls h3) (stateCycle d h3) e hlabel _ htime _ (u i) (a i)
    constants.two h3 hpat.1 rfl (fun _ _ => rfl) d0 d1 d2 d3

#print axioms caseIII_schedule

end Growth
