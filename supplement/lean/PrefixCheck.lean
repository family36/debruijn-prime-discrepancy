import GoalPrefix

/-!
# Prefix certificate check for order-three discrepancy

`v a b` is a proposed upper bound for the prefix count difference a minus b.
We check its range with the reverse entry and certify that all prefixes satisfy
the proposed bounds. Only the row of the new symbol can gain a larger difference.

Both loops are tail recursive. Counters use a length-indexed Array (`Vector`).
For constant-time word and certificate entries, there are p³ updates, p⁴ row
comparisons, p² width checks and p final count checks, with O(p) extra storage.
-/

namespace DBPrefix

open DBGoal

private def scan {n : ℕ} (f : Fin n → Bool) : (r : ℕ) → r ≤ n → Bool
  | 0, _ => true
  | r+1, h => if f ⟨r, h⟩ then scan f r (Nat.le_of_succ_le h) else false

@[inline] private def every {n : ℕ} (f : Fin n → Bool) : Bool := scan f n (Nat.le_refl n)

variable {p : ℕ}

@[inline] private def bump (c : Vector ℕ p) (x : Fin p) : Vector ℕ p :=
  c.set x.val (c[x.val] + 1)

variable [NeZero p]

private def loop (w : Word p) (v : Fin p → Fin p → ℕ) : ℕ → ℕ → Vector ℕ p → Bool
  | 0, _, c => every fun a : Fin p => decide (c[a.val] = p^2)
  | r+1, t, c =>
    let x := w (Fin.ofNat (p^3) t)
    let d := bump c x
    let k := d[x.val]
    if every (fun b : Fin p => decide (k ≤ d[b.val] + v x b)) then
      loop w v r (t+1) d
    else false

/-- Validate pair widths, prefix bounds, and final balance. -/
def check (w : Word p) (v : Fin p → Fin p → ℕ) : Bool :=
  (every fun a => every fun b => decide (v a b + v b a ≤ 3)) &&
  loop w v (p^3) 0 (Vector.replicate p 0)

private theorem scan_sound {n : ℕ} (f : Fin n → Bool) (r : ℕ) (hr : r ≤ n)
    (h : scan f r hr = true) (i : Fin n) (hi : i.val < r) : f i = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [scan] at h
    split at h
    · rename_i hlast
      by_cases he : i.val = r
      · exact (show i = ⟨r, hr⟩ from Fin.ext he) ▸ hlast
      · exact ih _ h (by omega)
    · contradiction

private theorem every_sound {n : ℕ} {f : Fin n → Bool} (h : every f = true) (i : Fin n) :
    f i = true :=
  scan_sound f n (Nat.le_refl _) h i i.isLt

private theorem bump_counts (w : Word p) (t : ℕ) (c : Vector ℕ p)
    (hc : ∀ a : Fin p, c[a.val] = count w 0 a t) (a : Fin p) :
    (bump c (w (Fin.ofNat (p^3) t)))[a.val] = count w 0 a (t+1) := by
  rw [count, zero_add, bump, Vector.getElem_set]
  by_cases he : w (Fin.ofNat (p^3) t) = a
  · simp only [he, hc, ite_true]
  · have hv : (w (Fin.ofNat (p^3) t)).val ≠ a.val := fun h => he (Fin.ext h)
    simp only [ite_eq_right he, ite_eq_right hv, hc, Nat.add_zero]

private def Within (w : Word p) (v : Fin p → Fin p → ℕ) (t : ℕ) : Prop :=
  ∀ s ≤ t, ∀ a b, count w 0 a s ≤ count w 0 b s + v a b

private theorem loop_sound (w : Word p) (v : Fin p → Fin p → ℕ)
    (r t : ℕ) (c : Vector ℕ p) (ht : t + r = p^3)
    (hc : ∀ a : Fin p, c[a.val] = count w 0 a t) (hv : Within w v t)
    (h : loop w v r t c = true) : Balanced w ∧ Within w v (p^3) := by
  induction r generalizing t c with
  | zero =>
    rw [Nat.add_zero] at ht
    subst t
    rw [loop] at h
    have hlast (a : Fin p) : c[a.val] = p^2 := of_decide_eq_true (every_sound h a)
    refine ⟨?_, hv⟩
    intro a b
    rw [← hc a, ← hc b, hlast, hlast]
  | succ r ih =>
    rw [loop] at h
    split at h
    · rename_i hrow
      refine ih (t+1) _ (by omega) (bump_counts w t c hc) ?_ h
      intro s hs a b
      rcases Nat.eq_or_lt_of_le hs with rfl | hs'
      · by_cases ha : w (Fin.ofNat (p^3) t) = a
        · subst a
          have hentry := of_decide_eq_true (every_sound hrow b)
          rw [bump_counts w t c hc, bump_counts w t c hc] at hentry
          exact hentry
        · have hpast := hv t (Nat.le_refl _) a b
          rw [count, count, zero_add, ite_eq_right ha]
          omega
      · exact hv s (by omega) a b
    · contradiction

/-- Successful checks certify the bound on *all* nonempty cyclic intervals. -/
theorem sound (w : Word p) (v : Fin p → Fin p → ℕ) (h : check w v = true) :
    AtMost w 3 := by
  rw [check, Bool.and_eq_true] at h
  have hzero : Within w v 0 := by
    intro s hs a b
    rw [Nat.eq_zero_of_le_zero hs]
    simp [count]
  obtain ⟨hbal, hv⟩ := loop_sound w v (p^3) 0 (Vector.replicate p 0) (Nat.zero_add _)
    (by intro a; simp [count]) hzero h.2
  apply (atMost_iff_prefix hbal 3).mpr
  intro a b _
  apply (prefixWidth_le_iff a b _).mpr
  intro s t
  have hr : v a b + v b a ≤ 3 :=
    of_decide_eq_true (every_sound (every_sound h.1 a) b)
  have ht := hv t.val (Nat.le_of_lt_succ t.isLt) a b
  have hs := hv s.val (Nat.le_of_lt_succ s.isLt) b a
  unfold prefixGap
  omega

#print axioms sound

end DBPrefix
