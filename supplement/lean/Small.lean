import Goal
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-! Explicit cyclic words from Section 6, checked by the kernel.
An inverse window table proves injectivity. For each ordered pair of symbols,
a two-bit potential at every vertex bounds all interval differences at once. -/

namespace DBSmall
open DBGoal

variable {p : ℕ} [NeZero p]

/-- The decimal expansion, padded on the left to p³ places, read cyclically. -/
def digits (p : ℕ) [NeZero p] (code : ℕ) : Word p := fun i =>
  Fin.ofNat p ((code / 10 ^ (p^3 - 1 - i.val)) % 10)

/-- Packed table indexed by the base-p code of a triple. -/
def lookup (bits tab : ℕ) (x : Fin p × Fin p × Fin p) : ℕ :=
  (tab >>> (bits * ((x.1.val * p + x.2.1.val) * p + x.2.2.val))) % (2 ^ bits)

theorem of_lookup (w : Word p) (bits tab : ℕ)
    (h : ∀ i, lookup bits tab (window w i) = i.val) : DeBruijn w := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro i j hij
    apply Fin.ext
    rw [← h i, ← h j, hij]
  · simp [pow_succ, Nat.mul_assoc]

/-- Each entry encodes the prefix count of a minus that of b,
shifted by a constant depending on (a,b). The verifier only needs
the cyclic difference equation, with no assumption on the shift. -/
def height (tab : ℕ) (a b : Fin p) (i : Fin (p^3)) : ℕ :=
  (tab >>> (2 * ((a.val * p + b.val) * p^3 + i.val))) % 4

theorem of_height (w : Word p) (tab : ℕ)
    (h : ∀ (a b : Fin p) (i : Fin (p^3)),
       height tab a b i + (if w i = a then 1 else 0) =
       height tab a b (i+1) + (if w i = b then 1 else 0)) : AtMost w 3 := by
  intro i l a b
  have telescope (k : ℕ) :
      count w i a k + height tab a b i =
      count w i b k + height tab a b (i + Fin.ofNat (p^3) k) := by
    induction k with
    | zero => simp [count]
    | succ k ih =>
      have step := h a b (i + Fin.ofNat (p^3) k)
      rw [count, count, advance_one]
      omega
  have bound (j : Fin (p^3)) : height tab a b j < 4 := Nat.mod_lt _ (by decide)
  have := telescope (l.val + 1)
  have := bound (i + Fin.ofNat (p^3) (l.val + 1))
  omega

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

-- w = 00010111
def w2 : Word 2 := digits 2 10111
private def inv2 : ℕ := 0xb9f888
private def heights2 : ℕ := 0x911b6ee40000

theorem db2 : DeBruijn w2 := of_lookup w2 3 inv2 (by decide +kernel)
theorem bound2 : AtMost w2 3 := of_height w2 heights2 (by decide +kernel)

theorem optimal2 : Optimal 2 := optimal_of_word (by decide) w2 db2 bound2

-- w = 000122021110022210102011212
def w3 : Word 3 := digits 3 122021110022210102011212
private def inv3 : ℕ := 0x35c4c1de5a6877cd9099414c34c558ac20
private def heights3 : ℕ := 0x11a5ae406e9156959af91aa641bee5a51bf916ea80000000000000e916655b90546d6a6506e559be416e99aa46fab900000000000000

theorem db3 : DeBruijn w3 := of_lookup w3 5 inv3 (by decide +kernel)
theorem bound3 : AtMost w3 3 := of_height w3 heights3 (by decide +kernel)

theorem optimal3 : Optimal 3 := optimal_of_word (by decide) w3 db3 bound3

-- w = 11232044010322414033314102220304114332124000434122343100121424300313244131200242311040233404211303422101344202133020144432301
def w5 : Word 5 := digits 5 11232044010322414033314102220304114332124000434122343100121424300313244131200242311040233404211303422101344202133020144432301
private def inv5 : ℕ := 0x75eda6286588bbb37aee762b7a87465c7cb5921503a8d0cb0adb15c92327be1f8169019483228343b7f87a7d11e4d1a9d8d6053fc8c606719a73b52dcc810debe52ba2174547e7dd0a3de4c057b89282e80f9469092f95a855768f53c0445403932a98d9c79e66fec42a7f2db29
private def heights5 : ℕ := 0x5ae4006aa455516a946a55a555a416ae95559aa65500654155506fa56a90156af90155ae556eaaba569559abfe6aaa65aaa5be9545a95006feaa946aa416affe4555aa416a55be95506a556b95aa945abeaba550551955566aa65569001aff905aabe56a96aa6559aa96ffe556fa55bfaa946eaa9516abeaae956b9aaaa51bff955baaae956b95aa5aaa5be9516aaa6559aaff9abeaaaf905a956fea800000000000000000000000000000000000000000000000000000000000000a6555a416a55be95aa455516afaae95056aa51a9556b95541bff900195559abe956a915545aa51aa900195559aa654016ae95a5556906a555ae4055055506ba556b95aa5aa9955a416a55bfaa9465556fa5541bff9559aaff915545abea9506feaa51aa915545a96aa6540195559a555a416aba56aff901556b955be9559aaa5be95aa416a55baaae9505516afa955ae56aa946aabe4006ffe6aaa65400000000000000000000000000000000000000000000000000000000000000feaafaae956b955baaa55be9516a5aaa59abfe6aaa9956ffe416aabe56aa519a5559aa6556901541545aa51955401a9506aa4006fa5556b91555aa416ae95001baaa55be95aa416aaf95aa946a556ba541545aafaae6aaa99559aa96ffe416a956eaaba55ae556ffe6aaa6559abfe9516a5aaa96f95aaa51bfaafaaaf9015505516a946aa4555aa416ae95a555a65401955566a9001be95541a955ae400000000000000000000000000000000000000000000000000000000000000155516a5aa9955a40556b955be95506aa51955401bfaa905aae9569559abfe5006fa5541a9569559aa65569001aa905aa40556b91556ae95415516a94655545aa946a55a5566aa5be95aa40556b9aaa905aabe4006aa655006eaaba541565aaa6559aa96feabeaba55ae6aabfe56af955bff905aaa946eaaa55be9516aeaaae95a5566aa5bfaa946aa416aaf955ae6aabfe40556fa5516a96aa65401800000000000000000000000000000000000000000000000000000000000000

theorem db5 : DeBruijn w5 := of_lookup w5 7 inv5 (by decide +kernel)
theorem bound5 : AtMost w5 3 := of_height w5 heights5 (by decide +kernel)

theorem optimal5 : Optimal 5 := optimal_of_word (by decide) w5 db5 bound5

end DBSmall
