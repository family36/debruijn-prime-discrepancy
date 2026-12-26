import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime

/-! Coverage of the prime cases in Table 1. -/

namespace DBCoverage

def middlePrimes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

def smallPrimes : List ℕ := 2 :: 3 :: middlePrimes

def exceptionalOrders : List (ℕ × ℕ) :=
  [(547, 14), (757, 9), (1093, 7), (3851, 11), (4561, 15), (797161, 13)]

def exceptional : List ℕ := exceptionalOrders.map Prod.fst

theorem list_sizes :
    smallPrimes.Nodup ∧ smallPrimes.length = 21 ∧
    middlePrimes.Nodup ∧ middlePrimes.length = 19 ∧
    exceptional.Nodup ∧ exceptional.length = 6 := by decide

private lemma small_check :
    ∀ p : Fin 74, p.val.Prime ↔ p.val ∈ smallPrimes := by decide

theorem small_iff {p : ℕ} : p ∈ smallPrimes ↔ p.Prime ∧ p ≤ 73 := by
  constructor
  · intro h
    have bound : ∀ n ∈ smallPrimes, n ≤ 73 := by decide
    have hle := bound p h
    exact ⟨(small_check ⟨p, Nat.lt_succ_of_le hle⟩).mpr h, hle⟩
  · rintro ⟨hp, hle⟩
    exact (small_check ⟨p, Nat.lt_succ_of_le hle⟩).mp hp

private lemma primes_exceptional : ∀ q ∈ exceptional, q.Prime := by
  norm_num [exceptional, exceptionalOrders]

/-- The row at index i gives the prime factors of 3^(i+1) - 1, with multiplicity. -/
def factors (i : Fin 15) : List ℕ :=
  [[2],
   [2, 2, 2],
   [2, 13],
   [2, 2, 2, 2, 5],
   [2, 11, 11],
   [2, 2, 2, 7, 13],
   [2, 1093],
   [2, 2, 2, 2, 2, 5, 41],
   [2, 13, 757],
   [2, 2, 2, 11, 11, 61],
   [2, 23, 3851],
   [2, 2, 2, 2, 5, 7, 13, 73],
   [2, 797161],
   [2, 2, 2, 547, 1093],
   [2, 11, 11, 13, 4561]].getD i.val []

theorem factor_table (i : Fin 15) :
    (factors i).prod = 3 ^ (i.val + 1) - 1 ∧
      ∀ q ∈ factors i, q.Prime ∧ (q ≤ 73 ∨ q ∈ exceptional) := by
  have rows : ∀ j : Fin 15, (factors j).prod = 3 ^ (j.val + 1) - 1 ∧
      ∀ q ∈ factors j, q ∈ smallPrimes ∨ q ∈ exceptional := by decide
  refine ⟨(rows i).1, ?_⟩
  intro q hq
  rcases (rows i).2 q hq with h | h
  · obtain ⟨hp, hb⟩ := small_iff.mp h
    exact ⟨hp, .inl hb⟩
  · exact ⟨primes_exceptional q h, .inr h⟩

private lemma mem_of_dvd_prod {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hl : ∀ q ∈ l, q.Prime) (hd : p ∣ l.prod) : p ∈ l := by
  induction l with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons q l ih =>
    rw [List.prod_cons, hp.dvd_mul] at hd
    rcases hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (hl q (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h))

theorem exceptional_of_dvd {p i : ℕ} (hp : p.Prime) (hlarge : 73 < p)
    (hi : 1 ≤ i) (hle : i ≤ 15) (hd : p ∣ 3 ^ i - 1) : p ∈ exceptional := by
  obtain _ | i := i
  · omega
  obtain ⟨hprod, hf⟩ := factor_table ⟨i, hle⟩
  change (factors ⟨i, hle⟩).prod = 3 ^ (i + 1) - 1 at hprod
  have hm := mem_of_dvd_prod hp (factors ⟨i, hle⟩) (fun q hq => (hf q hq).1)
    (hprod.symm ▸ hd)
  exact (hf p hm).2.resolve_left hlarge.not_ge

theorem pow_eq_one_iff (p i : ℕ) : (3 : ZMod p) ^ i = 1 ↔ p ∣ 3 ^ i - 1 := by
  have h : 1 ≤ (3 : ℕ) ^ i := Nat.one_le_pow _ _ (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h, Nat.cast_pow, Nat.cast_one,
    Nat.cast_ofNat, sub_eq_zero]

theorem order_pos {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    0 < orderOf (3 : ZMod p) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Finite (ZMod p)ˣ := .of_injective _ Units.val_injective
  have hunit : IsUnit ((3 : ℕ) : ZMod p) := ZMod.isUnit_prime_of_not_dvd Nat.prime_three
    (fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm)
  rw [Nat.cast_ofNat] at hunit
  exact hunit.isOfFinOrder.orderOf_pos

theorem short_order_iff {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    orderOf (3 : ZMod p) ≤ 15 ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 15 ∧ p ∣ 3 ^ i - 1 := by
  constructor
  · intro h
    exact ⟨_, order_pos hp hne, h, (pow_eq_one_iff _ _).mp (pow_orderOf_eq_one _)⟩
  · rintro ⟨i, hi, hle, hd⟩
    have hdiv : orderOf (3 : ZMod p) ∣ i :=
      orderOf_dvd_iff_pow_eq_one.mpr ((pow_eq_one_iff p i).mpr hd)
    exact (Nat.le_of_dvd hi hdiv).trans hle

theorem exceptional_orders {p n : ℕ} (h : (p, n) ∈ exceptionalOrders) :
    p.Prime ∧ 73 < p ∧ 1 ≤ n ∧ n ≤ 15 ∧ orderOf (3 : ZMod p) = n := by
  have tests : ∀ t ∈ exceptionalOrders,
      73 < t.1 ∧ 1 ≤ t.2 ∧ t.2 ≤ 15 ∧ t.1 ∣ 3 ^ t.2 - 1 ∧
        ∀ i : Fin t.2, 0 < i.val → ¬t.1 ∣ 3 ^ i.val - 1 := by decide
  obtain ⟨hlarge, hpos, hle, hd, hmin⟩ := tests (p, n) h
  have hp := primes_exceptional p (List.mem_map.mpr ⟨(p, n), h, rfl⟩)
  refine ⟨hp, hlarge, hpos, hle, (orderOf_eq_iff hpos).mpr ⟨(pow_eq_one_iff p n).mpr hd, ?_⟩⟩
  intro i hlt hi heq
  exact hmin ⟨i, hlt⟩ hi ((pow_eq_one_iff p i).mp heq)

theorem exceptional_iff {p : ℕ} :
    p ∈ exceptional ↔ p.Prime ∧ 73 < p ∧ orderOf (3 : ZMod p) ≤ 15 := by
  constructor
  · intro h
    obtain ⟨⟨q, n⟩, hqn, heq⟩ := List.mem_map.mp h
    change q = p at heq
    subst q
    obtain ⟨hp, hlarge, _, hle, ho⟩ := exceptional_orders hqn
    exact ⟨hp, hlarge, ho.le.trans hle⟩
  · rintro ⟨hp, hlarge, hshort⟩
    obtain ⟨i, hi, hle, hd⟩ := (short_order_iff hp (by omega)).mp hshort
    exact exceptional_of_dvd hp hlarge hi hle hd

theorem coverage {p : ℕ} (hp : p.Prime) :
    p ∈ smallPrimes ∨ (73 < p ∧ 16 ≤ orderOf (3 : ZMod p)) ∨ p ∈ exceptional := by
  rcases le_or_gt p 73 with hs | hl
  · exact .inl (small_iff.mpr ⟨hp, hs⟩)
  rcases le_or_gt (orderOf (3 : ZMod p)) 15 with hs | hh
  · exact .inr (.inr (exceptional_iff.mpr ⟨hp, hl, hs⟩))
  · exact .inr (.inl ⟨hl, hh⟩)

theorem four_cases {p : ℕ} (hp : p.Prime) :
    (p = 2 ∨ p = 3) ∨ (5 ≤ p ∧ p ≤ 73 ∧ p ∈ middlePrimes) ∨
      (73 < p ∧ 16 ≤ orderOf (3 : ZMod p)) ∨ p ∈ exceptional := by
  rcases coverage hp with h | h
  · have hb := (small_iff.mp h).2
    simp only [smallPrimes, List.mem_cons] at h
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · have lower : ∀ q ∈ middlePrimes, 5 ≤ q := by decide
      exact .inr (.inl ⟨lower p h, hb, h⟩)
  · exact .inr (.inr h)

end DBCoverage
