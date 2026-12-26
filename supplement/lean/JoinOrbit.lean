import Join
import Orbits
import Tour
import LiftPos

/-! Realize the vertices from the local proof inside the edge model.
The edge is indexed by its middle letter. The pair ending at that index
therefore belongs to its source. -/

namespace DBJoin
open DBOrbits DBEdges
noncomputable section

variable {p : ℕ} [Fact p.Prime] (d : Equiv.Perm (ZMod p))
variable {P : Type*} (q : (ZMod p → ℤ) → P)

def calendar (n : ℕ) := d n

def part (h3 : (3 : ZMod p) ≠ 0) (e : Edge d) : Cycles d h3 :=
  Quotient.mk _ e.1

def cycleAt (h3 : (3 : ZMod p) ≠ 0) (t : ℕ) (a : ZMod p) : Cycles d h3 :=
  Quotient.mk _ (t, a)

theorem cycle_label (h3 : (3 : ZMod p) ≠ 0) (hclose : centerNat d p = 0)
    (t : ℕ) (ht : t < p) (a : ZMod p) :
    cycleEquiv d (center d) h3 (center_step d hclose) (cycleAt d h3 t a) =
      cls h3 (a - centerNat d t) := by
  change cls h3 (a - center d (t : ZMod p)) = _
  rw [center, ZMod.val_natCast_of_lt ht]

theorem prior_nodup (t : ℕ) (ht : t ≤ p) : (prior (calendar d) t).Nodup := by
  induction t with
  | zero => simp [prior]
  | succ t ih =>
    have h : calendar d t ∉ prior (calendar d) t := by
      intro he
      obtain ⟨i, hi, e⟩ := List.mem_map.mp he
      have hi' := List.mem_range.mp hi
      have hval := congrArg ZMod.val (d.injective e)
      rw [ZMod.val_natCast_of_lt (by omega : i < p),
        ZMod.val_natCast_of_lt (by omega : t < p)] at hval
      omega
    have he : prior (calendar d) (t+1) =
        prior (calendar d) t ++ [calendar d t] := by simp [prior, List.range_succ]
    rw [he]
    exact (List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨h, ih (by omega)⟩))

theorem mem_prior (t : ℕ) (ht : t ≤ p) (x : ZMod p) :
    x ∈ prior (calendar d) t ↔ DBWidth.rank d x < t := by
  constructor
  · intro he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have hi' := List.mem_range.mp hi
    rw [DBWidth.rank, calendar, d.symm_apply_apply, ZMod.val_natCast_of_lt (by omega : i < p)]
    exact hi'
  · intro h
    exact List.mem_map.mpr ⟨(d.symm x).val, List.mem_range.mpr h, by simp [calendar]⟩

theorem position_width (t : ℕ) (ht : t < p) (w : List (ZMod p)) :
    position q (prior (calendar d) t ++ w) = q (DBWidth.pos d (t : ZMod p) w) := by
  rw [prior_position q _ _ _ (prior_nodup d t ht.le)]
  apply congrArg q
  funext x
  simp only [DBWidth.pos, mem_prior d t ht.le, ZMod.val_natCast_of_lt ht]

theorem block_eq_word (t : ℕ) (a : ZMod p) (ha : a ≠ calendar d t) :
    word d (t, a) = block p a (calendar d t) := by
  change DBWidth.word (calendar d t) a = _
  rw [DBWidth.word, ite_eq_right ha]
  apply List.ext_getElem
  · simp [DBWidth.block, block]
  · intro i hi hj
    simp only [DBWidth.block, block, List.getElem_ofFn, List.getElem_map,
      List.getElem_range, letter]
    have he : DBWidth.R p i = refLetter i := by
      match i with
      | 0 | 1 | n+2 => rfl
    rw [he]

/-- A split of a block determines the edge whose centre is the second
letter of the pair. The rank test and the prior list give equal positions. -/
theorem realize_inside (h3 : (3 : ZMod p) ≠ 0) (j : Cycles d h3)
    (v : (ZMod p × ZMod p) × (ZMod p → ℤ))
    (h : Inside DBLift.normPos p (calendar d) (cycleAt d h3) j v) :
    ∃ e : Edge d, part d h3 e = j ∧ ((prev e, current e), DBLift.pos e) = v := by
  rcases v with ⟨⟨x,y⟩,z⟩
  obtain ⟨t, a, l, r, ht, ha, hj, hw, hz⟩ := h
  change block p a (calendar d t) = l ++ [x,y] ++ r at hw
  change position DBLift.normPos (prior (calendar d) t ++ (l ++ [x,y])) = z at hz
  have hsplit := (block_eq_word d t a ha).trans hw
  rw [List.append_assoc] at hsplit
  have hlen : l.length + 1 < (word d (t, a)).length := by
    rw [hsplit]
    simp
  let e : Edge d := ⟨(t,a), ⟨l.length + 1, hlen⟩⟩
  have hx : prev e = x := by
    have hg : 0 < e.2.val := Nat.succ_pos _
    rw [prev, dite_eq_left hg]
    have hlt : l.length < (word d (t,a)).length := by omega
    change (word d (t,a))[l.length]'hlt = _
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlt, hsplit, List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have hy : current e = y := by
    change (word d (t,a))[l.length + 1]'hlen = _
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlen, hsplit, List.getElem?_append_right (by omega : l.length ≤ l.length + 1),
      Nat.add_sub_cancel_left]
    rfl
  have hz' : DBLift.pos e = z := by
    rw [position_width d _ t ht] at hz
    change DBLift.normPos (DBWidth.pos d (t : ZMod p)
      ((word d (t,a)).take (l.length + 1 + 1))) = _
    rw [hsplit, List.take_append, List.take_of_length_le (by omega : l.length ≤ l.length + 1 + 1),
        show l.length + 1 + 1 - l.length = 2 by omega]
    exact hz
  exact ⟨e, hj, Prod.ext (Prod.ext hx hy) hz'⟩

/-- The concrete lifted source graph on orbits is connected as soon as the
inside-vertex witnesses connect the orbits. -/
theorem joined_of_inside (h3 : (3 : ZMod p) ≠ 0)
    (hc : ∀ i j, Relation.ReflTransGen
      (Shares (Inside DBLift.normPos p (calendar d) (cycleAt d h3))) i j) :
    DBTour.Joined (fun e : Edge d => ((prev e, current e), DBLift.pos e)) (part d h3) :=
  to_targets _ _ _ (realize_inside d h3) hc

/-- The graph hypothesis for the Euler splice, obtained from the schedule,
closure, local checks and class graph of a certificate. -/
theorem certificate_joined (hp : 5 ≤ p) (hclose : centerNat d p = 0)
    (times : Set ℕ)
    (checks : ∀ t ∈ times, MatchAt p (calendar d) t (d (↑(t+1 : ℕ))) (d t))
    (hc : Connected (certEdges (calendar d) (centerNat d) (cls (three_ne_zero hp)) times)) :
    DBTour.Joined (fun e : Edge d => ((prev e, current e), DBLift.pos e))
      (part d (three_ne_zero hp)) :=
  joined_of_inside d _ (certificate_connected DBLift.normPos hp
    (calendar d) (centerNat d) (cls _) (cycleAt d _)
    (cycleEquiv d (center d) _ (center_step d hclose)) (cycle_label d _ hclose)
    times checks hc)

#print axioms realize_inside
#print axioms certificate_joined

end
end DBJoin
