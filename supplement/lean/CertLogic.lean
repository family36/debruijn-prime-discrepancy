import CertData
import Mathlib.Algebra.Field.ZMod

/-!
For the six certificates we use the sufficient tests of Section 7.
The four letters must satisfy the pattern of Lemma 7. For the orbit graph we use
a rooted ordering, a representative index and a power-of-three witness per symbol.
All fields of Tables are untrusted, including the inverse, offsets and witnesses.
-/

namespace DBCert

def d (p : ℕ) (z : Tables) (i : ℕ) : ZMod p := z.d i
def c (p : ℕ) (z : Tables) (i : ℕ) : ZMod p := z.c i

def R (p : ℕ) (z : Tables) : ℕ → ZMod p
  | 0 => d p z (z.t 0 + 1) - c p z (z.t 0)
  | i+1 => d p z (z.t i) - c p z (z.t i + 3)

/-- Executable checker. Primality and the lower bound on p are separate hypotheses.
The test at t+3 clears the denominator 3 before comparing in ZMod p. -/
def check (p : ℕ) (z : Tables) : Bool :=
  decide (c p z 0 = 0) &&
  decide (c p z p = 0) &&
  (List.range p).all (fun i =>
    decide ((z.inv (d p z i).val : ZMod p) = (i : ZMod p)) &&
    decide (c p z (i+1) = 3*c p z i - 2*d p z i) &&
    decide (z.j i ≤ z.m) &&
    decide ((i : ZMod p) = 3^(z.e i) * R p z (z.j i))) &&
  (List.range z.m).all (fun i =>
    let t := z.t i
    decide (t + 3 < p) &&
    decide (d p z (t+2) = d p z (t+1) + 2*(d p z t - d p z (t+1))) &&
    decide (3*d p z (t+3) = 3*d p z (t+1) + 2*(d p z t - d p z (t+1))) &&
    decide (z.j (d p z (t+1) - c p z t).val ≤ i))

structure Valid (p : ℕ) [Fact p.Prime] (z : Tables) : Prop where
  leftInv : Function.LeftInverse (fun x : ZMod p => (z.inv x.val : ZMod p))
    (fun x : ZMod p => d p z x.val)
  c0 : c p z 0 = 0
  cp : c p z p = 0
  step : ∀ i < p, c p z (i+1) = 3*c p z i - 2*d p z i
  pattern : ∀ i < z.m, let t := z.t i
    t + 3 < p ∧
    d p z (t+2) = d p z (t+1) + 2*(d p z t - d p z (t+1)) ∧
    d p z (t+3) = d p z (t+1) + 2/3*(d p z t - d p z (t+1))
  cover : ∀ x : ZMod p, z.j x.val ≤ z.m ∧ x = 3^(z.e x.val) * R p z (z.j x.val)
  earlier : ∀ i < z.m, z.j (d p z (z.t i+1) - c p z (z.t i)).val ≤ i

/-- Every successful check yields the algebraic conditions consumed by the
orbit and joining proofs. No table-generation procedure is assumed correct. -/
theorem check_sound {p : ℕ} [Fact p.Prime] {z : Tables}
    (hp : 5 ≤ p) (h : check p z = true) : Valid p z := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, hend⟩, hcol⟩, hrow⟩ := h
  refine ⟨?_, h0, hend, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ((hcol x.val x.val_lt).1.1.1).trans (ZMod.natCast_zmod_val x)
  · intro i hi
    exact (hcol i hi).1.1.2
  · intro i hi
    obtain ⟨⟨⟨hlt, h2⟩, h3⟩, _⟩ := hrow i hi
    refine ⟨hlt, h2, ?_⟩
    have hne : (3 : ZMod p) ≠ 0 := by
      have hn : ((3 : ℕ) : ZMod p) ≠ 0 :=
        fun he => Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
          ((ZMod.natCast_eq_zero_iff 3 p).mp he)
      simpa using hn
    apply mul_left_cancel₀ hne
    rw [mul_add, ← mul_assoc, show (3 : ZMod p) * (2 / 3) = 2 by
      rw [mul_comm, div_mul_cancel₀ _ hne]]
    exact h3
  · intro x
    have hx := hcol x.val x.val_lt
    exact ⟨hx.1.2, (ZMod.natCast_zmod_val x).symm.trans hx.2⟩
  · intro i hi
    exact (hrow i hi).2

end DBCert

#print axioms DBCert.check_sound
