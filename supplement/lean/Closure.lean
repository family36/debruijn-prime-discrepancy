import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.BigOperators.Fin
import Six

/-!
Section 5, Lemma 9. A family of K six-element
contribution sets is fixed before any of the choices are made.
-/

namespace DBClosure

open Finset
open scoped Pointwise

/-- Repeated Cauchy–Davenport, with the empty sumset equal to {0}. -/
theorem sumset_lower_bound {p K : ℕ} (hp : p.Prime)
    (A : Fin K → Finset (ZMod p)) (hA : ∀ j, (A j).card = 6) :
    min p (5 * K + 1) ≤ (∑ j, A j).card := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    let B : Fin K → Finset (ZMod p) := fun j => A j.succ
    have hB := ih B (fun j => hA j.succ)
    have hp' := hp.pos
    have h₁ : (A 0).Nonempty := card_pos.mp (by rw [hA]; decide)
    have h₂ : (∑ j, B j).Nonempty := card_pos.mp (by omega)
    rw [Fin.sum_univ_succ]
    refine le_trans ?_ (ZMod.cauchy_davenport hp h₁ h₂)
    rw [hA]
    dsimp only [B] at hB
    omega

/-- At the threshold, the contribution sumset covers the residue class ring. -/
theorem sumset_eq_univ {p K : ℕ} [NeZero p] (hp : p.Prime)
    (A : Fin K → Finset (ZMod p)) (hA : ∀ j, (A j).card = 6)
    (hK : p ≤ 5 * K + 1) :
    (∑ j, A j) = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, ZMod.card]
  simpa only [min_eq_left hK] using sumset_lower_bound hp A hA

/-- Choose a value in each set to realise any specified target. -/
theorem choose_sum {p K : ℕ} (hp : p.Prime)
    (A : Fin K → Finset (ZMod p)) (hA : ∀ j, (A j).card = 6)
    (hK : p ≤ 5 * K + 1) (target : ZMod p) :
    ∃ a : Fin K → ZMod p, (∀ j, a j ∈ A j) ∧ (∑ j, a j) = target := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have ht : target ∈ (List.ofFn A).sum := by
    rw [Fin.sum_ofFn, sumset_eq_univ hp A hA hK]
    exact Finset.mem_univ _
  obtain ⟨a, ha⟩ := Finset.mem_sum_list_ofFn.mp ht
  exact ⟨fun j => (a j).val, fun j => (a j).property, by rwa [Fin.sum_ofFn] at ha⟩

/-- A choice is an ordering of a triple, or any label for such an ordering.
    The six contributions of each triple must be distinct. -/
theorem choose_orderings {p K : ℕ} (hp : p.Prime) (hK : p ≤ 5 * K + 1)
    {α : Type*} [Fintype α] (hsix : Fintype.card α = 6)
    (score : Fin K → α → ZMod p) (hinj : ∀ j, Function.Injective (score j))
    (F : ZMod p) :
    ∃ order : Fin K → α, F + (∑ j, score j (order j)) = 0 := by
  let A (j : Fin K) : Finset (ZMod p) := Finset.univ.image (score j)
  have hA : ∀ j, (A j).card = 6 := by
    intro j
    exact (card_image_of_injective _ (hinj j)).trans (card_univ.trans hsix)
  obtain ⟨a, ha, hsum⟩ := choose_sum hp A hA hK (-F)
  have hw (j : Fin K) : ∃ t : α, score j t = a j := by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (ha j)
    exact ⟨t, ht⟩
  choose order horder using hw
  refine ⟨order, ?_⟩
  simp only [horder, hsum, add_neg_cancel]

/-- Number of triples extracted while at least nine elements remain. -/
def tripleCount (p m : ℕ) : ℕ := (p - 4 * m - 6) / 3

/-- The fixed tail has between six and eight elements. -/
theorem tail_size {p m : ℕ} (h : 9 ≤ p - 4 * m) :
    6 ≤ p - 4 * m - 3 * tripleCount p m ∧
    p - 4 * m - 3 * tripleCount p m ≤ 8 := by
  unfold tripleCount
  omega

/-- Section 8 corollary, using the coset count mℓ ≤ p − 1. -/
theorem tripleCount_bound {p m ℓ : ℕ} (hp : 48 ≤ p) (hℓ : 16 ≤ ℓ)
    (hm : m * ℓ ≤ p - 1) :
    9 ≤ p - 4 * m ∧ p ≤ 5 * tripleCount p m + 1 := by
  have h := (Nat.mul_le_mul_left m hℓ).trans hm
  unfold tripleCount
  omega

/-- Lemma 9 with the case (III) bounds substituted. -/
theorem closure_of_large_order {p m ℓ : ℕ} (hp : p.Prime) (hsize : 48 ≤ p)
    (hℓ : 16 ≤ ℓ) (hm : m * ℓ ≤ p - 1)
    {α : Type*} [Fintype α] (hsix : Fintype.card α = 6)
    (score : Fin (tripleCount p m) → α → ZMod p)
    (hinj : ∀ j, Function.Injective (score j)) (F : ZMod p) :
    ∃ order : Fin (tripleCount p m) → α, F + (∑ j, score j (order j)) = 0 :=
  choose_orderings hp (tripleCount_bound hsize hℓ hm).2 hsix score hinj F

private theorem realise_value {p : ℕ} [Fact p.Prime] {w x y z v : ZMod p}
    (hv : v ∈ DBSix.values w x y z) :
    ∃ a b c : ZMod p, [a, b, c].Perm [x, y, z] ∧ w * (9*a + 3*b + c) = v := by
  simp only [DBSix.values, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨x, y, z, .refl _, rfl⟩
  · exact ⟨x, z, y, .cons _ (.swap _ _ _), rfl⟩
  · exact ⟨y, x, z, .swap _ _ _, rfl⟩
  · exact ⟨y, z, x, .trans (.cons y (.swap x z [])) (.swap x y [z]), rfl⟩
  · exact ⟨z, x, y, .trans (.swap x z [y]) (.cons x (.swap y z [])), rfl⟩
  · exact ⟨z, y, x, .trans (.swap y z [x])
      (.trans (.cons y (.swap x z [])) (.swap x y [z])), rfl⟩

/-- Lemma 9 with actual permutations, given the six distinct contributions
    for each of the K triples, and F the sum of all fixed contributions. -/
theorem choose_triple_permutations {p K : ℕ} [Fact p.Prime] (hp : p.Prime) (hK : p ≤ 5 * K + 1)
    (w x y z : Fin K → ZMod p)
    (hsix : ∀ j, (DBSix.values (w j) (x j) (y j) (z j)).card = 6) (F : ZMod p) :
    ∃ a b c : Fin K → ZMod p,
      (∀ j, [a j, b j, c j].Perm [x j, y j, z j]) ∧
      F + (∑ j, w j * (9*a j + 3*b j + c j)) = 0 := by
  obtain ⟨v, hv, hsum⟩ := choose_sum hp _ hsix hK (-F)
  choose a b c hperm hvalue using fun j => realise_value (hv j)
  refine ⟨a, b, c, hperm, ?_⟩
  simp only [hvalue, hsum, add_neg_cancel]

variable {p : ℕ}

/-- Actual cₜ recurrence, with no normalization by a field element. -/
def step (c d : ZMod p) : ZMod p := 3 * c - 2 * d

private theorem fold_affine (l : List (ZMod p)) (x y : ZMod p) :
    l.foldl step x = (3 : ZMod p)^l.length * (x-y) + l.foldl step y := by
  induction l generalizing x y with
  | nil => simp
  | cons d l ih =>
    rw [List.foldl_cons, List.foldl_cons, List.length_cons, ih (step x d) (step y d)]
    unfold step
    rw [pow_succ]
    ring

def pack {K : ℕ} (a b c : Fin K → ZMod p) : List (ZMod p) :=
  (List.ofFn (fun j => [a j, b j, c j])).flatten

private theorem pack_perm {K : ℕ} (a b c x y z : Fin K → ZMod p)
    (h : ∀ j, [a j, b j, c j].Perm [x j, y j, z j]) :
    (pack a b c).Perm (pack x y z) := by
  induction K with
  | zero => simp [pack]
  | succ K ih =>
    simp only [pack, List.ofFn_succ, List.flatten_cons]
    exact (h 0).append (ih _ _ _ _ _ _ (fun j => h j.succ))

/-- Weight including the common factor −2 in cₚ. -/
def weight (p t : ℕ) {K : ℕ} (j : Fin K) : ZMod p :=
  (3 : ZMod p)^(3*(K-1-j.val) + t) * (-2)

private theorem fold_pack {K : ℕ} (a b c : Fin K → ZMod p)
    (r : List (ZMod p)) (s : ZMod p) :
    (pack a b c ++ r).foldl step s =
      (3 : ZMod p)^(3*K + r.length) * s + r.foldl step 0 +
        ∑ j, weight p r.length j * (9*a j + 3*b j + c j) := by
  induction K generalizing s with
  | zero =>
    simpa [pack] using fold_affine r s 0
  | succ K ih =>
    have he : pack a b c ++ r =
        a 0 :: b 0 :: c 0 :: (pack (fun j => a j.succ)
          (fun j => b j.succ) (fun j => c j.succ) ++ r) := by
      simp [pack, List.ofFn_succ]
    rw [he, List.foldl_cons, List.foldl_cons, List.foldl_cons, ih, Fin.sum_univ_succ]
    have hw (i : Fin K) : weight p r.length i.succ = weight p r.length i := by
      simp [weight, Nat.sub_sub, Nat.add_comm]
    simp only [hw]
    have hw0 : weight p r.length (0 : Fin (K+1)) =
        (3 : ZMod p)^(3*K + r.length) * (-2) := by simp [weight]
    rw [hw0, show 3*(K+1) + r.length = 3*K + r.length + 3 by omega, pow_add]
    unfold step
    ring

private theorem prefix_complement [NeZero p] (d : List (ZMod p)) (hnd : d.Nodup) :
    (d ++ (univ \ d.toFinset).toList).Perm univ.toList := by
  have hn : (d ++ (univ \ d.toFinset).toList).Nodup := by
    refine List.nodup_append.mpr ⟨hnd, Finset.nodup_toList _, ?_⟩
    rintro a ha b hb rfl
    exact (mem_sdiff.mp (mem_toList.mp hb)).2 (List.mem_toFinset.mpr ha)
  apply (List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).mpr
  intro x
  simp [or_not]

private theorem weight_ne_zero [Fact p.Prime] (hp : 5 ≤ p) {K t : ℕ} (j : Fin K) :
    weight p t j ≠ 0 := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    have h : ((3 : ℕ) : ZMod p) ≠ 0 :=
      fun e => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega)
        ((ZMod.natCast_eq_zero_iff 3 p).mp e)
    simpa using h
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 :=
      fun e => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega)
        ((ZMod.natCast_eq_zero_iff 2 p).mp e)
    simpa using h
  exact mul_ne_zero (pow_ne_zero _ h3) (neg_ne_zero.mpr h2)

/-- Complete a fixed duplicate-free prefix. The tail is chosen before the
    contribution sets are formed. The equality is the actual cₚ recurrence. -/
theorem complete_prefix [Fact p.Prime] (hp : 5 ≤ p) {K : ℕ}
    (hK : p ≤ 5*K + 1) (d : List (ZMod p)) (hnd : d.Nodup)
    (hlen : 3*K + 6 ≤ p - d.length) :
    ∃ suffix : List (ZMod p), (d ++ suffix).Perm univ.toList ∧
      (d ++ suffix).foldl (fun c x => 3*c - 2*x) 0 = 0 := by
  let s := univ \ d.toFinset
  have hs : 3*K + 6 ≤ s.card := by
    rw [show s = univ \ d.toFinset from rfl,
      card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, List.toFinset_card_of_nodup hnd]
    exact hlen
  obtain ⟨x, y, z, r, _, hrem, hvals⟩ := DBSix.choose_triples hp hs
  let F := (3 : ZMod p)^(3*K + r.length) * d.foldl step 0 + r.foldl step 0
  obtain ⟨a, b, c, hperm, hclose⟩ := choose_triple_permutations
    (Fact.out : p.Prime) hK (weight p r.length) x y z
    (fun j => hvals j _ (weight_ne_zero hp j)) F
  refine ⟨pack a b c ++ r, ?_, ?_⟩
  · have hr := ((pack_perm a b c x y z hperm).append_right r).trans hrem
    exact (hr.append_left d).trans (prefix_complement d hnd)
  · change (d ++ (pack a b c ++ r)).foldl step 0 = 0
    rw [List.foldl_append, fold_pack]
    exact hclose

/-- Section 8 corollary with m = (p−1)/ℓ. -/
theorem complete_large_order [Fact p.Prime] {m ℓ : ℕ} (hp : 48 ≤ p)
    (hℓ : 16 ≤ ℓ) (hm : m = (p - 1) / ℓ)
    (d : List (ZMod p)) (hlen : d.length = 4*m) (hnd : d.Nodup) :
    ∃ suffix : List (ZMod p), (d ++ suffix).Perm univ.toList ∧
      (d ++ suffix).foldl (fun c x => 3*c - 2*x) 0 = 0 := by
  have hm' : m * ℓ ≤ p - 1 := by rw [hm]; exact Nat.div_mul_le_self _ _
  obtain ⟨hn, hK⟩ := tripleCount_bound hp hℓ hm'
  exact complete_prefix (by omega) hK d hnd (by unfold tripleCount; omega)

end DBClosure

#print axioms DBClosure.complete_large_order
#print axioms DBClosure.closure_of_large_order
#print axioms DBClosure.tail_size
