import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.Count
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Coordinates are integer representatives. Equality up to adding a
constant is expressed by giving the constant, or by equality of all differences. -/

namespace DBWidth

variable {p : ℕ} {S : Type*} [DecidableEq S]

/-- A loop contributes just x. A block contributes one of every symbol and one extra x. -/
def Step (x : S) (w : List S) : Prop :=
  ∃ k : ℕ, k ≤ 1 ∧ ∀ a, w.count a = k + if x = a then 1 else 0

theorem loop_step (x : S) : Step x [x] := by
  exact ⟨0, by decide, fun a => by simp [List.count_singleton]⟩

theorem block_step {x : S} {w u : List S} (h : w.Perm (x :: u))
    (hn : u.Nodup) (ha : ∀ a, a ∈ u) : Step x w := by
  refine ⟨1, le_rfl, fun a => ?_⟩
  simp only [h.count_eq, List.count_cons, List.count_eq_one_of_mem hn (ha a), beq_iff_eq]

section Position

variable [NeZero p] (d : ZMod p ≃ S)

def rank (a : S) := (d.symm a).val

def pos (t : ZMod p) (w : List S) (a : S) : ℤ :=
  (if rank d a < t.val then 1 else 0) + (w.count a : ℤ)

def diff (t : ZMod p) (w : List S) (a b : S) : ℤ := pos d t w a - pos d t w b

omit [DecidableEq S] in
theorem rank_eq (t : ZMod p) (a : S) : d t = a ↔ rank d a = t.val := by
  constructor
  · rintro rfl
    simp [rank]
  · intro h
    have e := ZMod.val_injective p h
    exact (congrArg d e.symm).trans (d.apply_symm_apply a)

omit [NeZero p] in
theorem pos_next_letter (t : ZMod p) (w : List S) (i : ℕ) (hi : i < w.length) (a : S) :
    pos d t (w.take (i + 1)) a =
      pos d t (w.take i) a + if w[i] = a then 1 else 0 := by
  simp only [pos, List.take_succ_eq_append_getElem hi, List.count_append,
    List.count_singleton, beq_iff_eq]
  split_ifs <;> omega

/-- One clock tick, including the reset from the last time to zero. -/
theorem step_pos {t : ZMod p} {w : List S} (h : Step (d t) w) :
    ∃ c : ℤ, ∀ a, pos d t w a = pos d (t + 1) [] a + c := by
  obtain ⟨k, _, hk⟩ := h
  refine ⟨(k : ℤ) + (if t.val + 1 = p then 1 else 0), fun a => ?_⟩
  have ht := t.val_lt
  have ha : rank d a < p := (d.symm a).val_lt
  have hs : (t + 1).val = if t.val + 1 = p then 0 else t.val + 1 := by
    have hv : ((t.val + 1 : ℕ) : ZMod p) = t + 1 := by simp
    rw [← hv]
    split
    · rename_i e
      rw [e, ZMod.natCast_self, ZMod.val_zero]
    · exact ZMod.val_natCast_of_lt (by omega)
  simp only [pos, hk, rank_eq d t a, hs, List.count_nil]
  split_ifs <;> omega

theorem step_diff {t : ZMod p} {w : List S} (h : Step (d t) w) (a b : S) :
    diff d t w a b = diff d (t + 1) [] a b := by
  obtain ⟨c, hc⟩ := step_pos d h
  rw [diff, diff, hc a, hc b]
  omega

/-- Only the prefix count upper bounds are needed, regardless of the
location of the extra letter in a block. -/
theorem step_width {t : ZMod p} {w : List S} (h : Step (d t) w)
    (i : ℕ) {a b : S} (hab : rank d a < rank d b) :
    -1 ≤ diff d t (w.take i) a b ∧ diff d t (w.take i) a b ≤ 2 := by
  obtain ⟨k, hk, hw⟩ := h
  have hca := (List.take_sublist i w).count_le a
  have hcb := (List.take_sublist i w).count_le b
  simp only [hw, rank_eq d t a] at hca
  simp only [hw, rank_eq d t b] at hcb
  unfold diff pos
  split_ifs at * <;> omega

theorem diff_append {t : ZMod p} {w : List S} (h : Step (d t) w)
    (u : List S) (a b : S) : diff d t (w ++ u) a b = diff d (t + 1) u a b := by
  have e := step_diff d h a b
  simp only [diff, pos, List.count_append, List.count_nil] at e ⊢
  omega

/-- A sequence of steps with consecutive clock readings. -/
def Valid : ZMod p → List (List S) → Prop
  | _, [] => True
  | t, w :: ws => Step (d t) w ∧ Valid (t + 1) ws

theorem valid_end {t : ZMod p} {ws : List (List S)} (h : Valid d t ws) (a b : S) :
    diff d t ws.flatten a b = diff d (t + (ws.length : ZMod p)) [] a b := by
  induction ws generalizing t with
  | nil => simp
  | cons w ws ih =>
    rw [Valid] at h
    rw [List.flatten_cons, diff_append d h.1, ih h.2, List.length_cons, Nat.cast_succ,
      add_comm (ws.length : ZMod p) 1, add_assoc]

theorem valid_width {t : ZMod p} {ws : List (List S)} (h : Valid d t ws)
    (i : ℕ) {a b : S} (hab : rank d a < rank d b) :
    -1 ≤ diff d t (ws.flatten.take i) a b ∧ diff d t (ws.flatten.take i) a b ≤ 2 := by
  induction ws generalizing i t with
  | nil =>
    simp only [List.flatten_nil, List.take_nil, diff, pos, List.count_nil]
    split_ifs <;> omega
  | cons w ws ih =>
    rw [Valid] at h
    rw [List.flatten_cons]
    by_cases hi : i ≤ w.length
    · rw [List.take_append_of_le_length hi]
      exact step_width d h.1 i hab
    · rw [List.take_append, List.take_of_length_le (Nat.le_of_not_ge hi), diff_append d h.1]
      exact ih h.2 _

theorem valid_closed {t : ZMod p} {ws : List (List S)} (h : Valid d t ws)
    (he : t + (ws.length : ZMod p) = t) :
    p ∣ ws.length ∧ ∀ a b, ws.flatten.count a = ws.flatten.count b := by
  refine ⟨(ZMod.natCast_eq_zero_iff ws.length p).mp (add_left_cancel (he.trans
    (add_zero t).symm)), fun a b => ?_⟩
  have e := valid_end d h a b
  rw [he] at e
  simp only [diff, pos, List.count_nil] at e
  omega

end Position

section Concrete

variable [Fact p.Prime]

/-- Definitionally the reciprocal word of Section 3. -/
def R (p : ℕ) [Fact p.Prime] : ℕ → ZMod p
  | 0 => 0
  | 1 => -1 / 2
  | i + 2 => -1 / ((i : ZMod p) + 1)

def block (a δ : ZMod p) :=
  List.ofFn (fun i : Fin (p+1) => a + δ * R p i.val)

/-- The core is indexed by all field elements, with inverse of zero set to zero. -/
def coreWord (a δ : ZMod p) :=
  List.ofFn (fun i : Fin p => a + δ * (-1 / (i.val : ZMod p)))

theorem block_perm (a δ : ZMod p) :
    (block a δ).Perm ((a + δ * (-1 / 2)) :: coreWord a δ) := by
  cases p with
  | zero => exact (Nat.not_prime_zero (by exact Fact.out)).elim
  | succ m =>
    unfold block coreWord
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    simp only [Fin.val_zero, Fin.val_succ, R, Nat.cast_succ, Nat.cast_zero, div_zero,
      mul_zero, add_zero]
    exact List.Perm.swap _ _ _

theorem core_bijective (a δ : ZMod p) (hδ : δ ≠ 0) :
    Function.Bijective (fun i : Fin p => a + δ * (-1 / (i.val : ZMod p))) := by
  constructor
  · intro i j h
    simp only [add_right_inj, mul_right_inj' hδ, neg_div, one_div, neg_inj, inv_inj] at h
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt]
      using congrArg ZMod.val h
  · intro x
    let y := -((x - a) / δ)⁻¹
    refine ⟨⟨y.val, y.val_lt⟩, ?_⟩
    change a + δ * (-1 / (y.val : ZMod p)) = x
    rw [ZMod.natCast_zmod_val, neg_div, one_div]
    simp only [y, inv_neg, inv_inv, neg_neg]
    field_simp
    ring

theorem coeff_ne (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 := by
  have nz : ∀ j : ℕ, 0 < j → j < p → (j : ZMod p) ≠ 0 := by
    intro j hj hjp he
    have hg := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hjp, ZMod.val_zero] at hg
    omega
  exact ⟨by simpa using nz 2 (by omega) (by omega), by simpa using nz 3 (by omega) (by omega)⟩

def word (x a : ZMod p) : List (ZMod p) :=
  if a = x then [a] else block a (2 * (a - x))

theorem word_step (hp : 5 ≤ p) (x a : ZMod p) : Step x (word x a) := by
  unfold word
  split
  · rename_i h
    subst a
    exact loop_step _
  · rename_i h
    have h2 := (coeff_ne hp).1
    have hb := core_bijective a (2 * (a - x)) (mul_ne_zero h2 (sub_ne_zero.mpr h))
    have e : a + 2 * (a - x) * (-1 / 2) = x := by field_simp; ring
    have hperm := block_perm a (2 * (a - x))
    rw [e] at hperm
    exact block_step hperm (List.nodup_ofFn.mpr hb.1) (fun y => List.mem_ofFn.mpr (hb.2 y))

variable (d : Equiv.Perm (ZMod p))

def nextState (s : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (s.1 + 1, 3*s.2 - 2*d s.1)

/-- Unique transition, indexed by the given first letter. -/
theorem pair_unique (hp : 5 ≤ p) (a b : ZMod p) :
    ∃! t : ZMod p, (nextState d (t, a)).2 = b := by
  have h2 := (coeff_ne hp).1
  change ∃! t, 3*a - 2*d t = b
  refine ⟨d.symm ((3*a - b) / 2), ?_, ?_⟩
  · simp only [d.apply_symm_apply]
    field_simp
    ring
  · intro t he
    apply d.injective
    rw [d.apply_symm_apply, eq_div_iff h2, mul_comm, ← he]
    ring

theorem nextState_bijective (hp : 5 ≤ p) : Function.Bijective (nextState d) := by
  have h3 := (coeff_ne hp).2
  constructor
  · rintro ⟨t, a⟩ ⟨u, b⟩ he
    simp only [nextState, Prod.mk.injEq, add_left_inj] at he
    obtain ⟨rfl, h⟩ := he
    exact Prod.ext rfl (mul_left_cancel₀ h3 (sub_left_inj.mp h))
  · rintro ⟨u, b⟩
    refine ⟨(u - 1, (b + 2*d (u - 1)) / 3), ?_⟩
    simp [nextState, mul_div_cancel₀ _ h3]


/-- Step words, listed in the order in which the orbit visits them. -/
def steps : (ZMod p × ZMod p) → ℕ → List (List (ZMod p))
  | _, 0 => []
  | s, n + 1 => word (d s.1) s.2 :: steps (nextState d s) n

def text (s : ZMod p × ZMod p) (n : ℕ) := (steps d s n).flatten

theorem valid_steps (hp : 5 ≤ p) (s : ZMod p × ZMod p) (n : ℕ) :
    Valid d s.1 (steps d s n) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    rw [steps, Valid]
    exact ⟨word_step hp _ _, ih (nextState d s)⟩

theorem steps_length (s : ZMod p × ZMod p) (n : ℕ) : (steps d s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [steps, List.length_cons, ih]

theorem clock_iterate (s : ZMod p × ZMod p) (n : ℕ) :
    ((nextState d)^[n] s).1 = s.1 + (n : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', nextState, Nat.cast_succ]
    simp only [ih, add_assoc]

/-- Cycle balance. The initial state may be anywhere on the orbit. -/
theorem cycle_balanced (hp : 5 ≤ p) {s : ZMod p × ZMod p} {n : ℕ}
    (hs : (nextState d)^[n] s = s) :
    p ∣ n ∧ ∀ a b, (text d s n).count a = (text d s n).count b := by
  have h := valid_closed d (valid_steps d hp s n) (by rw [steps_length, ← clock_iterate, hs])
  rw [steps_length] at h
  exact h

def lower (a b : ZMod p) : ℤ := if rank d a < rank d b then -1 else -2

theorem lower_swap {a b : ZMod p} (hab : a ≠ b) :
    lower d b a = -lower d a b - 3 := by
  have h : rank d a ≠ rank d b := fun e =>
    hab (d.symm.injective (ZMod.val_injective p e))
  unfold lower
  split_ifs <;> omega

/-- Lemma 4 for arbitrary prefixes of the concrete concatenation, in both orders. -/
theorem text_width (hp : 5 ≤ p) (s : ZMod p × ZMod p) (n i : ℕ) (a b : ZMod p) :
    lower d a b ≤ diff d s.1 ((text d s n).take i) a b ∧
      diff d s.1 ((text d s n).take i) a b ≤ lower d a b + 3 := by
  rcases lt_trichotomy (rank d a) (rank d b) with h | h | h
  · rw [lower, ite_eq_left h]
    exact valid_width d (valid_steps d hp s n) i h
  · have e := d.symm.injective (ZMod.val_injective p h)
    subst b
    simp [diff, lower]
  · have e := valid_width d (valid_steps d hp s n) i h
    rw [lower, ite_eq_right h.not_gt]
    unfold text diff
    unfold diff at e
    omega

end Concrete

#print axioms DBWidth.cycle_balanced
#print axioms DBWidth.text_width
#print axioms DBWidth.nextState_bijective
#print axioms DBWidth.pair_unique
#print axioms DBWidth.pos_next_letter
#print axioms DBWidth.lower_swap
end DBWidth
