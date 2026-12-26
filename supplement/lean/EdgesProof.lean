import Edges
import Ratios

/-! Each edge represents one triple. The proof includes
both boundary positions of each block and the single-letter loops. -/

namespace DBEdges

variable {p : ℕ} [Fact p.Prime] {d : Equiv.Perm (ZMod p)}

private theorem len_loop {s : State p} (h : s.2 = d s.1) :
    (word d s).length = 1 := by
  simp [word, DBWidth.word, h]

private theorem len_block {s : State p} (h : s.2 ≠ d s.1) :
    (word d s).length = p + 1 := by
  simp [word, DBWidth.word, h, DBWidth.block]

private theorem step_ne_zero (hp : 5 ≤ p) {a x : ZMod p} (h : a ≠ x) :
    2 * (a - x) ≠ 0 :=
  mul_ne_zero (DBWidth.coeff_ne hp).1 (sub_ne_zero.mpr h)

/-- Separate loops from the extended block windows of Section 3. -/
def encode (hp : 5 ≤ p) (e : Edge d) : ZMod p ⊕ DBRatios.Params p :=
  if h : e.1.2 = d e.1.1 then .inl e.1.2
  else .inr (e.1.2, ⟨2 * (e.1.2 - d e.1.1), step_ne_zero hp h⟩,
    ⟨e.2.val, (len_block (s := e.1) h) ▸ e.2.isLt⟩)

/-- Read off the start, the next start and the centre index. -/
private def info : ZMod p ⊕ DBRatios.Params p → ZMod p × ZMod p × ℕ
  | .inl a => (a, a, 0)
  | .inr (a, δ, k) => (a, a + δ.val, k.val)

private theorem info_encode (hp : 5 ≤ p) (e : Edge d) :
    info (encode hp e) = (e.1.2, 3 * e.1.2 - 2 * d e.1.1, e.2.val) := by
  unfold encode
  split
  · rename_i h
    have hi := e.2.isLt
    have hl := len_loop (s := e.1) h
    simp only [info, Prod.mk.injEq, h]
    exact ⟨trivial, by ring, by omega⟩
  · simp only [info, Prod.mk.injEq]
    exact ⟨trivial, by ring, trivial⟩

theorem encode_injective (hp : 5 ≤ p) : Function.Injective (encode (d := d) hp) := by
  rintro ⟨⟨t, a⟩, ⟨i, hi⟩⟩ ⟨⟨u, b⟩, ⟨j, hj⟩⟩ h
  have eq := congrArg info h
  rw [info_encode, info_encode] at eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, e, rfl⟩ := eq
  have htu := d.injective (mul_left_cancel₀ (DBWidth.coeff_ne hp).1 (sub_right_injective e))
  subst u
  rfl

theorem encode_surjective (hp : 5 ≤ p) : Function.Surjective (encode (d := d) hp) := by
  rintro (a | ⟨a, ⟨δ, hδ⟩, i⟩)
  · let s : State p := (d.symm a, a)
    have h : s.2 = d s.1 := (d.apply_symm_apply a).symm
    refine ⟨⟨s, ⟨0, by rw [len_loop h]; decide⟩⟩, ?_⟩
    simp only [encode, h, ↓reduceDIte]
    exact congrArg Sum.inl h.symm
  · obtain ⟨t, ht, _⟩ := DBWidth.pair_unique d hp a (a + δ)
    change 3 * a - 2 * d t = a + δ at ht
    have hd : 2 * (a - d t) = δ := by linear_combination ht
    have h : a ≠ d t := by
      intro e
      apply hδ
      rw [← hd, e, sub_self, mul_zero]
    have hl := len_block (d := d) (s := (t, a)) h
    refine ⟨⟨(t, a), ⟨i.val, by rw [hl]; exact i.isLt⟩⟩, ?_⟩
    simp only [encode, h, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
    exact ⟨trivial, Subtype.ext hd, trivial⟩

private theorem R_compat (i : ℕ) : DBWidth.R p i = DBRatios.R p i := by
  match i with
  | 0 | 1 | _ + 2 => rfl

private theorem get_block {s : State p} (h : s.2 ≠ d s.1)
    {i : ℕ} (hi : i < (word d s).length) :
    (word d s)[i] = DBRatios.E s.2 (2 * (s.2 - d s.1)) (i + 1) := by
  have he := hi
  rw [len_block h] at he
  rw [DBRatios.E_block _ _ (by omega : i ≤ p)]
  simp only [word, DBWidth.word, h, ↓reduceIte, DBWidth.block, List.getElem_ofFn, R_compat]


private theorem loop_label (e : Edge d) (h : e.1.2 = d e.1.1) :
    label e = (e.1.2, e.1.2, e.1.2) := by
  rcases e with ⟨s, ⟨i, hi⟩⟩
  change s.2 = d s.1 at h
  have hl := len_loop (s := s) h
  have hi0 : i = 0 := by omega
  subst i
  simp [label, prev, current, nextLetter, word, DBWidth.word, h]
  ring

private theorem block_label (hp : 5 ≤ p) (e : Edge d) (h : e.1.2 ≠ d e.1.1) :
    label e = DBRatios.window
      (e.1.2, ⟨2 * (e.1.2 - d e.1.1), step_ne_zero hp h⟩,
        ⟨e.2.val, (len_block (s := e.1) h) ▸ e.2.isLt⟩) := by
  rcases e with ⟨s, ⟨i, hi⟩⟩
  change s.2 ≠ d s.1 at h
  have hl := len_block (s := s) h
  simp only [label, DBRatios.window, Prod.mk.injEq, prev, current, nextLetter]
  refine ⟨?_, get_block h hi, ?_⟩
  · split
    · rw [get_block h, Nat.sub_add_cancel (by omega)]
    · rw [show i = 0 by omega, DBRatios.E_first]
  · split
    · rw [get_block h]
    · rw [show i = p by omega, DBRatios.E_last hp]
      ring

theorem label_encode (hp : 5 ≤ p) (e : Edge d) :
    label e = DBRatios.label (encode hp e) := by
  unfold encode
  split
  · exact loop_label e ‹_›
  · exact block_label hp e ‹_›

/-- Window coverage with the centres indexing the windows of all states. -/
theorem label_bijective (d : Equiv.Perm (ZMod p)) (hp : 5 ≤ p) :
    Function.Bijective (label (d := d)) := by
  have eq : label (d := d) = DBRatios.label ∘ encode hp := funext (label_encode hp)
  rw [eq]
  exact (DBRatios.label_bijective hp).comp ⟨encode_injective hp, encode_surjective hp⟩

end DBEdges
