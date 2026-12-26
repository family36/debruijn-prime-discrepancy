import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The reciprocal word and its extended blocks

All lengths are encoded by bounds on natural indices.  The final theorem
`window_unique` quantifies over actual positions of a length-(p+3) word.
-/

namespace DBRatios

variable {p : ℕ} [Fact p.Prime]

/-- The prefix of length p+1 is the word R. -/
def R (p : ℕ) [Fact p.Prime] : ℕ → ZMod p
  | 0 => 0
  | 1 => -1 / 2
  | i + 2 => -1 / ((i : ZMod p) + 1)

def z (p : ℕ) [Fact p.Prime] (i : ℕ) := R p (i + 1) - R p i

def rho (p : ℕ) [Fact p.Prime] (i : ℕ) := z p (i + 1) / z p i

private theorem cast_inj {i j : ℕ} (hi : i < p) (hj : j < p)
    (e : (i : ZMod p) = (j : ZMod p)) : i = j := by
  simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj]
    using congrArg ZMod.val e

private theorem cast_ne_zero {i : ℕ} (lo : 0 < i) (hi : i < p) :
    (i : ZMod p) ≠ 0 := by
  intro h
  exact lo.ne' (cast_inj hi (by omega : 0 < p) (by simpa using h))

private theorem two_ne (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  simpa using cast_ne_zero (by decide : 0 < 2) (by omega : 2 < p)

abbrev NZ (p : ℕ) := {x : ZMod p // x ≠ 0}

private theorem card_nz : Fintype.card (NZ p) = p - 1 := by
  change Fintype.card {x : ZMod p // ¬ x = 0} = p - 1
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]

private theorem nonzero_unique (f : Fin (p - 1) → ZMod p)
    (hf : ∀ i, f i ≠ 0) (hinj : Function.Injective f)
    {x : ZMod p} (hx : x ≠ 0) : ∃! i, f i = x := by
  let g (i : Fin (p - 1)) : NZ p := ⟨f i, hf i⟩
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ e => hinj (congrArg Subtype.val e), by rw [Fintype.card_fin, card_nz]⟩
  obtain ⟨i, hi⟩ := hg.2 ⟨x, hx⟩
  have he : f i = x := congrArg Subtype.val hi
  exact ⟨i, he, fun _ hj => hinj (hj.trans he.symm)⟩

theorem R_tail_ne_zero {i : ℕ} (hi : i + 2 ≤ p) : R p (i + 2) ≠ 0 := by
  apply div_ne_zero (neg_ne_zero.mpr one_ne_zero)
  simpa using cast_ne_zero (by omega : 0 < i + 1) (by omega : i + 1 < p)

/-- R1: the tail R₂ through Rₚ lists every nonzero letter exactly once. -/
theorem R_tail_unique {x : ZMod p} (hx : x ≠ 0) :
    ∃! i : Fin (p - 1), R p (i.val + 2) = x := by
  apply nonzero_unique (fun i => R p (i.val + 2)) _ _ hx
  · intro i
    exact R_tail_ne_zero (by omega)
  · intro i j hij
    simp only [R, neg_div, one_div, neg_inj, inv_inj, add_left_inj] at hij
    exact Fin.ext (cast_inj (by omega : i.val < p) (by omega : j.val < p) hij)

theorem R_end (hp : 5 ≤ p) : R p p = 1 := by
  have he : ((p - 2 : ℕ) : ZMod p) + 1 = -1 := by
    have e : ((p - 2 : ℕ) : ZMod p) + 2 = 0 := by
      simpa using (show (((p - 2 + 2 : ℕ)) : ZMod p) = 0 by
        rw [Nat.sub_add_cancel (by omega), ZMod.natCast_self])
    linear_combination e
  conv_lhs => arg 2; rw [← Nat.sub_add_cancel (by omega : 2 ≤ p)]
  rw [R, he, div_self (neg_ne_zero.mpr one_ne_zero)]

theorem R_repeat : R p 1 = R p 3 := by
  simp only [R, Nat.cast_one, one_add_one_eq_two]

theorem z_zero : z p 0 = -1 / 2 := by simp [z, R]

theorem z_one (hp : 5 ≤ p) : z p 1 = -1 / 2 := by
  have h2 := two_ne hp
  simp only [z, R, Nat.cast_zero, zero_add, div_one]
  field_simp
  ring

theorem z_tail {i : ℕ} (hi : i + 2 < p) :
    z p (i + 2) = 1 / (((i : ZMod p) + 2) * (i + 1)) := by
  have h1 : (i : ZMod p) + 1 ≠ 0 := by
    simpa using cast_ne_zero (by omega : 0 < i + 1) (by omega : i + 1 < p)
  have h2 : (i : ZMod p) + 2 ≠ 0 := by
    simpa using cast_ne_zero (by omega : 0 < i + 2) hi
  change -1 / (((i + 1 : ℕ) : ZMod p) + 1) - (-1 / ((i : ZMod p) + 1)) = _
  rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  field_simp
  ring

/-- R2. -/
theorem z_ne_zero (hp : 5 ≤ p) {i : ℕ} (hi : i < p) : z p i ≠ 0 := by
  match i with
  | 0 => rw [z_zero]; exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (two_ne hp)
  | 1 => rw [z_one hp]; exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (two_ne hp)
  | j + 2 =>
    rw [z_tail hi]
    apply div_ne_zero one_ne_zero
    apply mul_ne_zero
    · simpa using cast_ne_zero (by omega : 0 < j + 2) hi
    · simpa using cast_ne_zero (by omega : 0 < j + 1) (by omega : j + 1 < p)

theorem rho_zero (hp : 5 ≤ p) : rho p 0 = 1 := by
  rw [rho, z_one hp, z_zero]
  exact div_self (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (two_ne hp))

theorem rho_one (hp : 5 ≤ p) : rho p 1 = -1 := by
  have h2 := two_ne hp
  rw [rho, z_tail (by omega : 0 + 2 < p), z_one hp]
  simp only [Nat.cast_zero, zero_add, mul_one]
  field_simp

theorem rho_tail {i : ℕ} (hi : i + 3 < p) :
    rho p (i + 2) = ((i : ZMod p) + 1) / (i + 3) := by
  have h1 : (i : ZMod p) + 1 ≠ 0 := by
    simpa using cast_ne_zero (by omega : 0 < i + 1) (by omega : i + 1 < p)
  have h2 : (i : ZMod p) + 2 ≠ 0 := by
    simpa using cast_ne_zero (by omega : 0 < i + 2) (by omega : i + 2 < p)
  have h3 : (i : ZMod p) + 3 ≠ 0 := by
    simpa using cast_ne_zero (by omega : 0 < i + 3) hi
  rw [rho, z_tail (by omega : i + 1 + 2 < p), z_tail (by omega : i + 2 < p)]
  rw [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ZMod p) + 2 = 3 by ring,
    add_assoc, one_add_one_eq_two]
  field_simp

/-- On positive indices the ratio is the same fractional linear map
applied to the indices 0,2,3,...,p-2 in that order. -/
private def idx (i : ℕ) := if i = 1 then 0 else i

private theorem rho_pos (hp : 5 ≤ p) {i : ℕ} (hi : 0 < i) (hi' : i + 1 < p) :
    rho p i = ((idx i : ZMod p) - 1) / (idx i + 1 : ZMod p) := by
  match i with
  | 0 => omega
  | 1 => simp [rho_one hp, idx]
  | i + 2 =>
    rw [rho_tail hi', idx, ite_eq_right (by omega), Nat.cast_add, Nat.cast_ofNat]
    congr 1 <;> ring

omit [Fact p.Prime] in
private theorem idx_bound {i : ℕ} (hi : i + 1 < p) : idx i + 1 < p := by
  unfold idx
  split <;> omega

private theorem idx_nonzero {i : ℕ} (hi : i + 1 < p) :
    (idx i : ZMod p) + 1 ≠ 0 := by
  simpa using cast_ne_zero (Nat.succ_pos _) (idx_bound hi)

private theorem rho_ne_one (hp : 5 ≤ p) {i : ℕ} (hi : 0 < i) (hi' : i + 1 < p) :
    rho p i ≠ 1 := by
  rw [rho_pos hp hi hi']
  intro h
  have he := (div_eq_iff (idx_nonzero hi')).mp h
  apply two_ne hp
  linear_combination -he

theorem rho_inj (hp : 5 ≤ p) {i j : ℕ} (hi : i + 1 < p) (hj : j + 1 < p)
    (h : rho p i = rho p j) : i = j := by
  by_cases e : i = 0
  · subst i
    rw [rho_zero hp] at h
    by_contra hne
    exact rho_ne_one hp (by omega) hj h.symm
  by_cases e' : j = 0
  · subst j
    rw [rho_zero hp] at h
    exact (rho_ne_one hp (by omega) hi h).elim
  rw [rho_pos hp (by omega) hi, rho_pos hp (by omega) hj,
    div_eq_div_iff (idx_nonzero hi) (idx_nonzero hj)] at h
  have hm : (2 : ZMod p) * idx i = 2 * idx j := by linear_combination h
  have he := cast_inj (by have := idx_bound hi; omega : idx i < p)
    (by have := idx_bound hj; omega : idx j < p) (mul_left_cancel₀ (two_ne hp) hm)
  unfold idx at he
  split_ifs at he <;> omega

/-- R3: each nonzero ratio occurs at exactly one internal window. -/
theorem rho_unique (hp : 5 ≤ p) {x : ZMod p} (hx : x ≠ 0) :
    ∃! i : Fin (p - 1), rho p i.val = x := by
  apply nonzero_unique (fun i => rho p i.val) _ _ hx
  · intro i
    exact div_ne_zero (z_ne_zero hp (by omega)) (z_ne_zero hp (by omega))
  · intro i j hij
    exact Fin.ext (rho_inj hp (by omega) (by omega) hij)

/-- Repeat the first and last letters, then apply the block's affine map.
Read on indices 0,...,p+2. -/
def E (a d : ZMod p) (k : ℕ) : ZMod p :=
  a + d * R p (min (k - 1) p)

theorem E_first (a d : ZMod p) : E a d 0 = a := by simp [E, R]

theorem E_block (a d : ZMod p) {i : ℕ} (hi : i ≤ p) :
    E a d (i + 1) = a + d * R p i := by
  simp [E, min_eq_left hi]

theorem E_last (hp : 5 ≤ p) (a d : ZMod p) : E a d (p + 2) = a + d := by
  simp [E, R_end hp]

/-- Forward difference of the extended word. -/
def dz (a d : ZMod p) (k : ℕ) : ZMod p := E a d (k + 1) - E a d k

theorem dz_first (a d : ZMod p) : dz a d 0 = 0 := by
  simp [dz, E]

theorem dz_last (a d : ZMod p) : dz a d (p + 1) = 0 := by
  simp [dz, E]

theorem dz_inner (a d : ZMod p) {i : ℕ} (hi : i < p) :
    dz a d (i + 1) = d * z p i := by
  rw [dz, E_block _ _ hi, E_block _ _ hi.le, z]
  ring

theorem dz_ne_zero (hp : 5 ≤ p) (a : ZMod p) {d : ZMod p} (hd : d ≠ 0)
    {i : ℕ} (hi : 0 < i) (hi' : i ≤ p) : dz a d i ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [dz_inner a d (by omega : k < p)]
  exact mul_ne_zero hd (z_ne_zero hp (by omega))

/-- If the two difference pairs coincide, then both windows start
at the same index. Boundary windows are detected by a zero component. -/
theorem position_unique (hp : 5 ≤ p) {a d b e : ZMod p} (hd : d ≠ 0) (he : e ≠ 0)
    {i j : ℕ} (hi : i ≤ p) (hj : j ≤ p)
    (hs : dz a d i = dz b e j) (ht : dz a d (i + 1) = dz b e (j + 1)) :
    i = j := by
  by_cases hi0 : i = 0
  · rw [hi0, dz_first] at hs
    by_contra h
    exact dz_ne_zero hp b he (by omega) hj hs.symm
  by_cases hj0 : j = 0
  · rw [hj0, dz_first] at hs
    exact (dz_ne_zero hp a hd (by omega) hi hs).elim
  by_cases hip : i = p
  · rw [hip, dz_last] at ht
    by_contra h
    exact dz_ne_zero hp b he (Nat.succ_pos j) (by omega) ht.symm
  by_cases hjp : j = p
  · rw [hjp, dz_last] at ht
    exact (dz_ne_zero hp a hd (Nat.succ_pos i) (by omega) ht).elim
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hr := congrArg₂ (· / ·) ht hs
  rw [dz_inner _ _ (by omega : u + 1 < p), dz_inner _ _ (by omega : u < p),
    dz_inner _ _ (by omega : v + 1 < p), dz_inner _ _ (by omega : v < p),
    mul_div_mul_left _ _ hd, mul_div_mul_left _ _ he] at hr
  exact congrArg Nat.succ (rho_inj hp (by omega : u + 1 < p) (by omega : v + 1 < p) hr)

abbrev Params (p : ℕ) := ZMod p × NZ p × Fin (p + 1)
abbrev Triple (p : ℕ) := ZMod p × ZMod p × ZMod p

def window (q : Params p) : Triple p :=
  let s := E q.1 q.2.1.val
  let i := q.2.2.val
  (s i, s (i + 1), s (i + 2))

theorem window_nonconstant (hp : 5 ≤ p) (q : Params p) (x : ZMod p) :
    window q ≠ (x, x, x) := by
  rcases q with ⟨a, ⟨d, hd⟩, ⟨i, hi⟩⟩
  intro h
  simp only [window, Prod.mk.injEq] at h
  by_cases hi0 : i = 0
  · apply dz_ne_zero hp a hd (Nat.succ_pos i) (by omega)
    rw [dz, h.2.2, h.2.1, sub_self]
  · apply dz_ne_zero hp a hd (by omega : 0 < i) (by omega)
    rw [dz, h.2.1, h.1, sub_self]

theorem window_inj (hp : 5 ≤ p) :
    Function.Injective (window (p := p)) := by
  rintro ⟨a, ⟨d, hd⟩, ⟨i, hi⟩⟩ ⟨b, ⟨e, he⟩, ⟨j, hj⟩⟩ h
  simp only [window, Prod.mk.injEq] at h
  have hs : dz a d i = dz b e j := congrArg₂ (· - ·) h.2.1 h.1
  have ht : dz a d (i + 1) = dz b e (j + 1) := congrArg₂ (· - ·) h.2.2 h.2.1
  have hij := position_unique hp hd he (by omega : i ≤ p) (by omega : j ≤ p) hs ht
  subst j
  have hde : d = e := by
    cases i with
    | zero =>
      rw [dz_inner a d (by omega : 0 < p), dz_inner b e (by omega : 0 < p)] at ht
      exact mul_right_cancel₀ (z_ne_zero hp (by omega : 0 < p)) ht
    | succ i =>
      rw [dz_inner a d (by omega : i < p), dz_inner b e (by omega : i < p)] at hs
      exact mul_right_cancel₀ (z_ne_zero hp (by omega : i < p)) hs
  subst e
  have hab : a = b := add_right_cancel h.1
  subst b
  rfl

/-- Adjoin one copy of each constant word to count all triples. -/
def label : ZMod p ⊕ Params p → Triple p
  | .inl x => (x, x, x)
  | .inr q => window q

theorem label_bijective (hp : 5 ≤ p) : Function.Bijective (label (p := p)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (x | q) (y | r) h
    · exact congrArg Sum.inl (congrArg Prod.fst h)
    · exact (window_nonconstant hp r x h.symm).elim
    · exact (window_nonconstant hp q y h).elim
    · exact congrArg Sum.inr (window_inj hp h)
  · simp only [Params, Triple, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      card_nz, ZMod.card]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [hk, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

/-- Lemma 3: for every nonconstant target (x,y,w), exactly one
(start, nonzero step, window index) gives that target. -/
theorem window_unique (hp : 5 ≤ p) {x y w : ZMod p} (h : x ≠ y ∨ y ≠ w) :
    ∃! q : Params p, window q = (x, y, w) := by
  obtain ⟨a | q, he⟩ := (label_bijective hp).2 (x, y, w)
  · simp only [label, Prod.mk.injEq] at he
    exact (h.elim (fun hxy => hxy (he.1.symm.trans he.2.1))
      (fun hyw => hyw (he.2.1.symm.trans he.2.2))).elim
  · exact ⟨q, he, fun _ hr => window_inj hp (hr.trans he.symm)⟩

end DBRatios
