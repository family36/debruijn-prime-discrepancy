import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.LinearCombination

namespace DBSix

open Finset
variable {p : ℕ} [Fact p.Prime]

/-- The six exceptional ratios in Lemma 9. They need not themselves be distinct. -/
def badRatios (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  {-3, -1 / 3, 4, 1 / 4, 4 / 3, 3 / 4}

/-- Exactly the contributions of the six displayed orders, with the common weight. -/
def values (w x y z : ZMod p) : Finset (ZMod p) :=
  {w * (9*x + 3*y + z), w * (9*x + 3*z + y),
   w * (9*y + 3*x + z), w * (9*y + 3*z + x),
   w * (9*z + 3*x + y), w * (9*z + 3*y + x)}

private theorem card_six {α : Type} [DecidableEq α] (a b c d e f : α)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (af : a ≠ f)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (bf : b ≠ f)
    (cd : c ≠ d) (ce : c ≠ e) (cf : c ≠ f)
    (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f) :
    ({a,b,c,d,e,f} : Finset α).card = 6 := by
  rw [card_insert_of_notMem (by simp [ab, ac, ad, ae, af]),
      card_insert_of_notMem (by simp [bc, bd, be, bf]),
      card_insert_of_notMem (by simp [cd, ce, cf]),
      card_insert_of_notMem (by simp [de, df]), card_pair ef]

private theorem small_ne {n : ℕ} (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt hn hnp ((ZMod.natCast_eq_zero_iff n p).mp h)

/-- Each collision would annihilate a nonzero multiple of a pairwise difference
or force one of the forbidden ratios. All 15 pairs are checked. -/
theorem card_values (hp : 5 ≤ p) {w x y z : ZMod p} (hw : w ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hr : (y - z) / (x - z) ∉ badRatios p) : (values w x y z).card = 6 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using (small_ne (p := p) (n := 2) (by decide) (by omega))
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using (small_ne (p := p) (n := 3) (by decide) (by omega))
  have h4 : (4 : ZMod p) ≠ 0 := by
    simpa using (small_ne (p := p) (n := 4) (by decide) (by omega))
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by linear_combination]
    exact mul_ne_zero h2 h3
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 * 4 by linear_combination]
    exact mul_ne_zero h2 h4
  have hd := sub_ne_zero.mpr hxz
  simp only [badRatios, mem_insert, mem_singleton, not_or] at hr
  obtain ⟨ra, rb, rc, rd, re, rf⟩ := hr
  rw [div_eq_iff hd] at ra rc
  rw [div_eq_div_iff hd h3] at rb re
  rw [div_eq_div_iff hd h4] at rd rf
  unfold values
  apply card_six
  all_goals
    intro h
    have eq := mul_left_cancel₀ hw h
  · apply mul_ne_zero h2 (sub_ne_zero.mpr hyz)
    linear_combination eq
  · apply mul_ne_zero h6 (sub_ne_zero.mpr hxy)
    linear_combination eq
  · apply mul_ne_zero h2 (sub_ne_zero.mpr re)
    linear_combination -eq
  · apply mul_ne_zero h2 (sub_ne_zero.mpr ra)
    linear_combination eq
  · apply mul_ne_zero h8 hd
    linear_combination eq
  · apply mul_ne_zero h2 (sub_ne_zero.mpr rf)
    linear_combination -eq
  · apply mul_ne_zero h8 (sub_ne_zero.mpr hxy)
    linear_combination eq
  · apply mul_ne_zero h6 hd
    linear_combination eq
  · apply mul_ne_zero h2 (sub_ne_zero.mpr rc)
    linear_combination -eq
  · apply mul_ne_zero h2 hd
    linear_combination eq
  · apply mul_ne_zero h8 (sub_ne_zero.mpr hyz)
    linear_combination eq
  · apply mul_ne_zero h2 (sub_ne_zero.mpr rb)
    linear_combination eq
  · apply mul_ne_zero h2 (sub_ne_zero.mpr rd)
    linear_combination eq
  · apply mul_ne_zero h6 (sub_ne_zero.mpr hyz)
    linear_combination eq
  · apply mul_ne_zero h2 (sub_ne_zero.mpr hxy)
    linear_combination eq

theorem card_badRatios_le (p : ℕ) [Fact p.Prime] : (badRatios p).card ≤ 6 := by
  unfold badRatios
  repeat' refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (card_singleton _).le

/-- Any prescribed distinct endpoints admit a safe middle element. -/
theorem choose_middle {s : Finset (ZMod p)} (hs : 9 ≤ s.card)
    {x z : ZMod p} (hxz : x ≠ z) :
    ∃ y ∈ s, x ≠ y ∧ y ≠ z ∧ (y - z) / (x - z) ∉ badRatios p := by
  let t := (badRatios p).image (fun r => r * (x - z) + z)
  have ht : t.card ≤ 6 := card_image_le.trans (card_badRatios_le p)
  have hu : (insert x (insert z t)).card ≤ 8 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ ht)))
  by_contra h
  have hsub : s ⊆ insert x (insert z t) := by
    intro y hy
    by_cases hxy : x = y
    · exact mem_insert.mpr (.inl hxy.symm)
    by_cases hyz : y = z
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl hyz)))
    have hr : (y - z) / (x - z) ∈ badRatios p :=
      by_contra fun hn => h ⟨y, hy, hxy, hyz, hn⟩
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
      (mem_image.mpr ⟨_, hr, by
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hxz), sub_add_cancel]⟩))))
  have := (card_le_card hsub).trans hu
  omega

private theorem take_out {α : Type} [DecidableEq α] {s : Finset α} {x : α}
    (hx : x ∈ s) : (x :: (s.erase x).toList).Perm s.toList := by
  have h := toList_insert (notMem_erase x s)
  rw [insert_erase hx] at h
  exact h.symm

/-- Select k disjoint triples and a fixed tail. The list permutation accounts
for the whole input, including when the tail length is not a multiple of three. -/
theorem choose_triples (hp : 5 ≤ p) {k : ℕ} {s : Finset (ZMod p)}
    (hs : 3*k + 6 ≤ s.card) :
    ∃ (x y z : Fin k → ZMod p) (r : List (ZMod p)),
      r.length = s.card - 3*k ∧
      ((List.ofFn (fun j => [x j, y j, z j])).flatten ++ r).Perm s.toList ∧
      ∀ (j : Fin k) (w : ZMod p), w ≠ 0 → (values w (x j) (y j) (z j)).card = 6 := by
  induction k generalizing s with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, s.toList, by simp, by simp, ?_⟩
    exact fun j => Fin.elim0 j
  | succ k ih =>
    obtain ⟨x, hx, z, hz, hxz⟩ := one_lt_card.mp (show 1 < s.card by omega)
    obtain ⟨y, hy, hxy, hyz, hr⟩ := choose_middle (s := s) (by omega) hxz
    have hy' : y ∈ s.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
    have hz' : z ∈ (s.erase x).erase y :=
      mem_erase.mpr ⟨hyz.symm, mem_erase.mpr ⟨hxz.symm, hz⟩⟩
    let t := ((s.erase x).erase y).erase z
    have ht : t.card = s.card - 3 := by
      unfold t
      rw [card_erase_of_mem hz', card_erase_of_mem hy', card_erase_of_mem hx]
      omega
    obtain ⟨X, Y, Z, r, hlen, hperm, hcard⟩ := ih (s := t) (by omega)
    refine ⟨Fin.cons x X, Fin.cons y Y, Fin.cons z Z, r, by omega, ?_, ?_⟩
    · simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
        List.cons_append, List.nil_append]
      exact ((((hperm.cons z).trans (take_out hz')).cons y).trans
        (take_out hy')).cons x |>.trans (take_out hx)
    · intro j w hw
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact card_values hp hw hxy hxz hyz hr
      | succ j =>
        simp only [Fin.cons_succ]
        exact hcard j w hw

end DBSix

#print axioms DBSix.card_values
#print axioms DBSix.choose_middle
#print axioms DBSix.choose_triples
