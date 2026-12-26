import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Growing the connected prefix (Lemma 8)

The order of the classes is arbitrary, with the singleton zero class last.
No rearrangement or closure of the suffix is used here.
-/

namespace Growth

/-- A union bound for four maps with a common forbidden set. -/
theorem avoidFour {A B : Type*} [DecidableEq A] [DecidableEq B]
    (G : Finset A) (U : Finset B) (f g h k : A → B)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hh : Function.Injective h) (hk : Function.Injective k)
    (hsize : 4 * U.card < G.card) :
    ∃ x ∈ G, f x ∉ U ∧ g x ∉ U ∧ h x ∉ U ∧ k x ∉ U := by
  let bad (t : A → B) := G.filter fun x => t x ∈ U
  have bound (t : A → B) (ht : Function.Injective t) : (bad t).card ≤ U.card := by
    exact Finset.card_le_card_of_injOn t
      (fun _ hx => (Finset.mem_filter.mp hx).2) ht.injOn
  have hlt : ((bad f ∪ bad g) ∪ (bad h ∪ bad k)).card < G.card := by
    apply lt_of_le_of_lt _ hsize
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)).trans ?_
    have hfcard := bound f hf
    have hgcard := bound g hg
    have hhcard := bound h hh
    have hkcard := bound k hk
    omega
  obtain ⟨x, hx, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [bad, Finset.mem_union, Finset.mem_filter, hx, true_and, not_or] at hnot
  exact ⟨x, hx, hnot.1.1, hnot.1.2, hnot.2⟩

section Algebra
variable {K : Type*} [Field K]

/-- The correction parameter with target v in the next class. -/
def alpha (v u : K) : K := (v - 27 * u) / 69

theorem target (h69 : (69 : K) ≠ 0) (v u : K) :
    27 * u + 69 * alpha v u = v := by
  rw [alpha, mul_div_cancel₀ _ h69, add_sub_cancel]

/-- Clearing denominators gives exactly the three nontrivial affine coordinates. -/
theorem forms (h69 : (69 : K) ≠ 0) (c v u : K) :
    23 * (c + u + 3 * alpha v u - c) = v - 4 * u ∧
    23 * (c + u + 6 * alpha v u - c) = 2 * v - 31 * u ∧
    69 * (c + u + 2 * alpha v u - c) = 2 * v + 15 * u := by
  have t := target h69 v u
  refine ⟨?_, ?_, ?_⟩
  · linear_combination t
  · linear_combination 2 * t
  · linear_combination 2 * t

/-- Pattern of Lemma 7, in order. -/
def block (c u a : K) : List K :=
  [c + u + 3 * a, c + u, c + u + 6 * a, c + u + 2 * a]

theorem block_nodup (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (c u a : K) (ha : a ≠ 0) : (block c u a).Nodup := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have h6 : (6 : K) ≠ 0 := by
    rw [show (6 : K) = 2 * 3 by norm_num]
    exact mul_ne_zero h2 h3
  simp only [block, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h; apply mul_ne_zero h3 ha; linear_combination h
  · intro h; apply mul_ne_zero h3 ha; linear_combination -h
  · intro h; apply ha; linear_combination h
  · intro h; apply mul_ne_zero h6 ha; linear_combination -h
  · intro h; apply mul_ne_zero h2 ha; linear_combination -h
  · intro h; apply mul_ne_zero h4 ha; linear_combination h

/-- The four coordinates are injective in u, for a fixed c and v. -/
theorem injections (h69 : (69 : K) ≠ 0) (h4 : (4 : K) ≠ 0)
    (h31 : (31 : K) ≠ 0) (h15 : (15 : K) ≠ 0) (c v : K) :
    Function.Injective (fun u => c + u + 3 * alpha v u) ∧
    Function.Injective (fun u => c + u) ∧
    Function.Injective (fun u => c + u + 6 * alpha v u) ∧
    Function.Injective (fun u => c + u + 2 * alpha v u) := by
  refine ⟨?_, fun _ _ h => add_left_cancel h, ?_, ?_⟩
  · intro x y h
    dsimp only at h
    have e := (forms h69 c v x).1
    rw [h, (forms h69 c v y).1] at e
    exact mul_left_cancel₀ h4 (sub_right_inj.mp e.symm)
  · intro x y h
    dsimp only at h
    have e := (forms h69 c v x).2.1
    rw [h, (forms h69 c v y).2.1] at e
    exact mul_left_cancel₀ h31 (sub_right_inj.mp e.symm)
  · intro x y h
    dsimp only at h
    have e := (forms h69 c v x).2.2
    rw [h, (forms h69 c v y).2.2] at e
    exact mul_left_cancel₀ h15 (add_left_cancel e.symm)

/-- Field constants needed by the construction. -/
structure Constants (K : Type*) [Field K] : Prop where
  two : (2 : K) ≠ 0
  three : (3 : K) ≠ 0
  four : (4 : K) ≠ 0
  fifteen : (15 : K) ≠ 0
  thirtyOne : (31 : K) ≠ 0
  sixtyNine : (69 : K) ≠ 0

/-- One step, including the case where the target class consists of zero. -/
theorem choose [DecidableEq K] (hc : Constants K) (G : Finset K)
    (d : List K) (c v : K) (hsize : 4 * d.length < G.card)
    (hsep : ∀ u ∈ G, 27 * u ≠ v) :
    ∃ u ∈ G, ∃ a : K, a ≠ 0 ∧ 27 * u + 69 * a = v ∧
      (block c u a).Nodup ∧ d.Disjoint (block c u a) := by
  obtain ⟨hf,hg,hh,hk⟩ := injections hc.sixtyNine hc.four hc.thirtyOne hc.fifteen c v
  obtain ⟨u,hu,h1,h2,h3,h4⟩ := avoidFour G d.toFinset _ _ _ _ hf hg hh hk
    (lt_of_le_of_lt (Nat.mul_le_mul_left 4 d.toFinset_card_le) hsize)
  have ht := target hc.sixtyNine v u
  have ha : alpha v u ≠ 0 := by
    intro he
    apply hsep u hu
    simpa [he] using ht
  refine ⟨u, hu, alpha v u, ha, ht, block_nodup hc.two hc.three c u _ ha, ?_⟩
  intro x hxd hxb
  have hx := List.mem_toFinset.mpr hxd
  simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hxb
  rcases hxb with rfl | rfl | rfl | rfl
  · exact h1 hx
  · exact h2 hx
  · exact h3 hx
  · exact h4 hx

/-- Starting at zero, evaluate c at the end of a prefix. -/
def center (d : List K) : K := d.foldl (fun c x => 3 * c - 2 * x) 0

def Pattern (d : List K) (i : ℕ) (u a : K) : Prop :=
  a ≠ 0 ∧ (d.drop (4*i)).take 4 = block (center (d.take (4*i))) u a

theorem Pattern.append {d : List K} {i : ℕ} {u a : K} (h : Pattern d i u a)
    (s : List K) (hl : 4*i + 4 ≤ d.length) : Pattern (d ++ s) i u a := by
  refine ⟨h.1, ?_⟩
  have hi : 4*i ≤ d.length := by omega
  rw [List.take_append_of_le_length hi, List.drop_append_of_le_length hi,
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  exact h.2

omit [Field K] in
/-- The classes numbered at most i form the reservoir at stage i. -/
def reservoir [Fintype K] (cls : K → ℕ) (i : ℕ) : Finset K :=
  Finset.univ.filter fun x => cls x ≤ i

omit [Field K] in
@[simp] theorem mem_reservoir [Fintype K] {cls : K → ℕ} {i : ℕ} {x : K} :
    x ∈ reservoir cls i ↔ cls x ≤ i := by simp [reservoir]

omit [Field K] in
theorem card_reservoir [Fintype K] (cls : K → ℕ) (m l : ℕ)
    (hc : ∀ j < m, l ≤ (Finset.univ.filter fun x => cls x = j).card)
    (i : ℕ) (hi : i < m) : (i+1)*l ≤ (reservoir cls i).card := by
  classical
  induction i with
  | zero => simpa [reservoir] using hc 0 hi
  | succ i ih =>
    have he : reservoir cls (i+1) =
        reservoir cls i ∪ (Finset.univ.filter fun x => cls x = i+1) := by
      ext x
      simp only [mem_reservoir, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdis : Disjoint (reservoir cls i)
        (Finset.univ.filter fun x => cls x = i+1) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have hx := mem_reservoir.mp h1
      have hy := (Finset.mem_filter.mp h2).2
      omega
    rw [he, Finset.card_union_of_disjoint hdis, Nat.succ_mul (i+1)]
    exact Nat.add_le_add (ih (by omega)) (hc (i+1) hi)

/-- Append four fresh letters at each step; the center is computed from the
actual list, so the previous choices impose no extra hypothesis on c. -/
theorem grow [Fintype K] (hc : Constants K) (m l : ℕ) (cls : K → ℕ)
    (hcard : ∀ j < m, l ≤ (Finset.univ.filter fun x => cls x = j).card)
    (hnext : ∀ i < m, ∃ v, cls v = i+1)
    (hstable : ∀ u, cls (27 * u) = cls u)
    (hstar : ∀ i < m, 16*i < (i+1)*l)
    (n : ℕ) (hn : n ≤ m) :
    ∃ d : List K, d.length = 4*n ∧ d.Nodup ∧
      ∀ i < n, ∃ u a : K, Pattern d i u a ∧ cls u ≤ i ∧ cls (27*u + 69*a) = i+1 := by
  classical
  induction n with
  | zero => exact ⟨[], rfl, List.nodup_nil, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨d, hd, hnd, hprev⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := hnext n hn
    have hsize : 4*d.length < (reservoir cls n).card := by
      rw [hd, ← Nat.mul_assoc]
      exact (hstar n hn).trans_le (card_reservoir cls m l hcard n hn)
    have hsep : ∀ u ∈ reservoir cls n, 27 * u ≠ v := by
      intro u hu he
      have h := hstable u
      rw [he,hv] at h
      have := mem_reservoir.mp hu
      omega
    obtain ⟨u, hu, a, ha, ht, hb, hdis⟩ :=
      choose hc _ d (center d) v hsize hsep
    refine ⟨d ++ block (center d) u a, ?_, hnd.append hb hdis, ?_⟩
    · rw [List.length_append, hd, Nat.mul_succ]
      rfl
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · obtain ⟨u', a', hp, hu', ht'⟩ := hprev i hlt
        exact ⟨u', a', hp.append _ (by omega), hu', ht'⟩
      · refine ⟨u,a,⟨ha,?_⟩, mem_reservoir.mp hu, by rw [ht,hv]⟩
        rw [← hd, List.drop_left, List.take_left]
        rfl

variable {C : Type*} {m : ℕ}

/-- The edge family records exactly one edge per four-letter pattern. -/
def Edge (cls : K → C) (u a : Fin m → K) (x y : C) : Prop :=
  ∃ i : Fin m, cls (u i) = x ∧ cls (27*u i + 69*a i) = y

/-- Any edge from a lower-numbered class to each successive class suffices. -/
theorem connected (cls : K → C) (e : C ≃ Fin (m+1)) (u a : Fin m → K)
    (hs : ∀ i : Fin m, (e (cls (u i))).val ≤ i.val)
    (ht : ∀ i : Fin m, (e (cls (27*u i + 69*a i))).val = i.val+1) :
    ∀ x y, Relation.EqvGen (Edge cls u a) x y := by
  let root := e.symm 0
  have reach : ∀ n : ℕ, ∀ x : C, (e x).val = n →
      Relation.EqvGen (Edge cls u a) root x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      cases n with
      | zero =>
        have he : x = root := e.injective (by
          rw [show root = e.symm 0 from rfl, e.apply_symm_apply]
          exact Fin.ext hx)
        rw [he]
        exact .refl _
      | succ n =>
        have hm := (e x).isLt
        let i : Fin m := ⟨n, by omega⟩
        have hle : (e (cls (u i))).val ≤ n := hs i
        have he : cls (27*u i + 69*a i) = x :=
          e.injective (Fin.ext ((ht i).trans hx.symm))
        exact .trans _ _ _ (ih _ (Nat.lt_succ_of_le hle) _ rfl)
          (.rel _ _ ⟨i, rfl, he⟩)
  intro x y
  exact .trans _ _ _ (.symm _ _ (reach _ x rfl)) (reach _ y rfl)

/-- A labelling of classes can always be numbered with the zero class last. -/
theorem enumerate_last [Finite C] (hcard : Nat.card C = m+1) (z : C) :
    ∃ e : C ≃ Fin (m+1), (e z).val = m := by
  classical
  let _ := Fintype.ofFinite C
  let f := Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card (α := C)).symm.trans hcard)
  refine ⟨f.trans (Equiv.swap (f z) (Fin.last m)), ?_⟩
  simp

/-- The desired prefix, with witnesses and connectivity on the original labels. -/
def ExistsPrefix (cls : K → C) (m : ℕ) : Prop :=
  ∃ (d : List K) (u a : Fin m → K), d.length = 4*m ∧ d.Nodup ∧
    (∀ i : Fin m, Pattern d i.val (u i) (a i)) ∧
    ∀ x y, Relation.EqvGen (Edge cls u a) x y

/-- Derive the required fibre-size bounds from the action of powers of 3.
The one-way implication suffices in addition to the cardinality of the labels. -/
theorem prefix_of_labels [Fintype K] [Finite C] (hc : Constants K)
    (cls : K → C) (hsurj : Function.Surjective cls)
    (hcard : Nat.card C = m+1)
    (hpow : ∀ u (n : ℕ), cls (3^n * u) = cls u)
    (hstar : ∀ i < m, 16*i < (i+1)*orderOf (3 : K)) :
    ExistsPrefix cls m := by
  classical
  obtain ⟨e, he⟩ := enumerate_last hcard (cls 0)
  let f : K → ℕ := fun x => (e (cls x)).val
  have hall : ∀ j ≤ m, ∃ x, f x = j := by
    intro j hj
    obtain ⟨x,hx⟩ := hsurj (e.symm ⟨j,Nat.lt_succ_of_le hj⟩)
    exact ⟨x, by simp [f,hx]⟩
  have hbound : ∀ j < m, orderOf (3 : K) ≤ (Finset.univ.filter fun x => f x = j).card := by
    intro j hj
    obtain ⟨x,hx⟩ := hall j hj.le
    have hx0 : x ≠ 0 := by
      intro hz
      subst x
      exact hj.ne (hx.symm.trans he)
    refine Finset.le_card_of_inj_on_range (fun n => (3 : K)^n * x) ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change (e (cls (3^i * x))).val = j
        rw [hpow]
        exact hx⟩
    · intro i hi k hk h
      exact pow_injOn_Iio_orderOf hi hk (mul_right_cancel₀ hx0 h)
  have hstable : ∀ x, f (27*x) = f x := by
    intro x
    simp only [f, show (27 : K) = 3^3 by norm_num, hpow]
  obtain ⟨d, hd, hnd, hsteps⟩ := grow hc m (orderOf (3 : K)) f hbound
    (fun i hi => hall (i+1) hi) hstable hstar m le_rfl
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice (fun i : Fin m => hsteps i.val i.isLt)
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice hu
  exact ⟨d,u,a,hd,hnd,fun i => (ha i).1,
    connected cls e u a (fun i => (ha i).2.1) (fun i => (ha i).2.2)⟩

end Algebra

section Prime
variable {p : ℕ} [hp : Fact p.Prime]

/-- The five primes excluded by the nonzero constants in the growth argument. -/
theorem constants_prime (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (h23 : p ≠ 23) (h31 : p ≠ 31) : Constants (ZMod p) := by
  have nz (n : ℕ) (hn : n.Prime) (hne : p ≠ n) : (n : ZMod p) ≠ 0 :=
    fun h => hne ((Nat.prime_dvd_prime_iff_eq hp.out hn).mp
      ((ZMod.natCast_eq_zero_iff n p).mp h))
  have a : (2 : ZMod p) ≠ 0 := by simpa using nz 2 (by decide) h2
  have b : (3 : ZMod p) ≠ 0 := by simpa using nz 3 (by decide) h3
  have c : (5 : ZMod p) ≠ 0 := by simpa using nz 5 (by decide) h5
  have d : (23 : ZMod p) ≠ 0 := by simpa using nz 23 (by decide) h23
  have e : (31 : ZMod p) ≠ 0 := by simpa using nz 31 (by decide) h31
  refine ⟨a, b, ?_, ?_, e, ?_⟩
  · rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero a a
  · rw [show (15 : ZMod p) = 3 * 5 by norm_num]; exact mul_ne_zero b c
  · rw [show (69 : ZMod p) = 3 * 23 by norm_num]; exact mul_ne_zero b d

theorem star_of_sixteen {l : ℕ} (hl : 16 ≤ l) (i : ℕ) : 16*i < (i+1)*l := by
  have h := Nat.mul_le_mul_left (i+1) hl
  omega
end Prime

#print axioms avoidFour
#print axioms grow
#print axioms prefix_of_labels
#print axioms constants_prime

end Growth
