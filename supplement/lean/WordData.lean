import Goal
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-! Case II. Test for the inverse table of a cyclic word.
The file contains p³ symbols, p² proposed bounds on the prefix differences,
then p³ inverse positions. Each digit is a printable ASCII byte minus 33.
Each position is represented by three digits in radix 94, most significant first.
Malformed inputs still denote total functions, subject to exactly the same tests.
-/

namespace DBWord
open DBGoal

private def digit (b : ByteArray) (i : ℕ) : ℕ :=
  if h : i < b.size then b[i].toNat - 33 else 0

def word (p : ℕ) [NeZero p] (b : ByteArray) : Word p := fun i =>
  Fin.ofNat p (digit b i.val)

variable {p : ℕ}

def gap (b : ByteArray) (x y : Fin p) : ℕ :=
  digit b (p^3 + x.val * p + y.val)

def inv (b : ByteArray) (t : Fin p × Fin p × Fin p) : ℕ :=
  let i := p^3 + p^2 + 3 * ((t.1.val * p + t.2.1.val) * p + t.2.2.val)
  (digit b i * 94 + digit b (i+1)) * 94 + digit b (i+2)

private theorem all_sound {n : ℕ} (f : (i : ℕ) → i < n → Bool)
    (h : n.all f = true) (i : ℕ) (hi : i < n) : f i hi = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.all, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.2
    · exact ih _ h.1 hlt

variable [NeZero p]

def windows (w : Word p) (g : Fin p × Fin p × Fin p → ℕ) : Bool :=
  (p^3).all fun i hi => decide (g (window w ⟨i, hi⟩) = i)

theorem windows_sound (w : Word p) (g : Fin p × Fin p × Fin p → ℕ)
    (h : windows w g = true) : DeBruijn w := by
  have left (i : Fin (p^3)) : g (window w i) = i.val :=
    of_decide_eq_true (all_sound _ h i.val i.isLt)
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro i j hij
    apply Fin.ext
    rw [← left i, ← left j, hij]
  · simp [pow_succ, Nat.mul_assoc]

end DBWord
