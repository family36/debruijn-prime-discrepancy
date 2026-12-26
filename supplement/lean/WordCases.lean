import WordData
import PrefixCheck

/-!
Case II. The seventeen prime alphabet sizes from 11 to 73.

The soundness proof works for arbitrary packed bytes. Only the finite
verification of each particular byte array uses native_decide and trusts
Lean's compiled evaluation. WordPack.py reconstructs the inputs from the NPY files.

See supplement/README.md for the build and table checks.
-/

namespace DBWord
open DBGoal

def check (p : ℕ) [NeZero p] (b : ByteArray) : Bool :=
  windows (word p b) (inv b) && DBPrefix.check (word p b) (gap b)

theorem sound (p : ℕ) [NeZero p] (hp : 2 ≤ p) (b : ByteArray)
    (h : check p b = true) : Optimal p := by
  rw [check, Bool.and_eq_true] at h
  exact optimal_of_word hp (word p b)
    (windows_sound _ (inv b) h.1) (DBPrefix.sound _ (gap b) h.2)

#print axioms sound

private def b11 : ByteArray := (include_str "packed/word11.txt").toUTF8
theorem optimal11 : Optimal 11 := sound 11 (by decide) b11 (by native_decide)
#print axioms optimal11

private def b13 : ByteArray := (include_str "packed/word13.txt").toUTF8
theorem optimal13 : Optimal 13 := sound 13 (by decide) b13 (by native_decide)
#print axioms optimal13

private def b17 : ByteArray := (include_str "packed/word17.txt").toUTF8
theorem optimal17 : Optimal 17 := sound 17 (by decide) b17 (by native_decide)
#print axioms optimal17

private def b19 : ByteArray := (include_str "packed/word19.txt").toUTF8
theorem optimal19 : Optimal 19 := sound 19 (by decide) b19 (by native_decide)
#print axioms optimal19

private def b23 : ByteArray := (include_str "packed/word23.txt").toUTF8
theorem optimal23 : Optimal 23 := sound 23 (by decide) b23 (by native_decide)
#print axioms optimal23

private def b29 : ByteArray := (include_str "packed/word29.txt").toUTF8
theorem optimal29 : Optimal 29 := sound 29 (by decide) b29 (by native_decide)
#print axioms optimal29

private def b31 : ByteArray := (include_str "packed/word31.txt").toUTF8
theorem optimal31 : Optimal 31 := sound 31 (by decide) b31 (by native_decide)
#print axioms optimal31

private def b37 : ByteArray := (include_str "packed/word37.txt").toUTF8
theorem optimal37 : Optimal 37 := sound 37 (by decide) b37 (by native_decide)
#print axioms optimal37

private def b41 : ByteArray := (include_str "packed/word41.txt").toUTF8
theorem optimal41 : Optimal 41 := sound 41 (by decide) b41 (by native_decide)
#print axioms optimal41

private def b43 : ByteArray := (include_str "packed/word43.txt").toUTF8
theorem optimal43 : Optimal 43 := sound 43 (by decide) b43 (by native_decide)
#print axioms optimal43

private def b47 : ByteArray := (include_str "packed/word47.txt").toUTF8
theorem optimal47 : Optimal 47 := sound 47 (by decide) b47 (by native_decide)
#print axioms optimal47

private def b53 : ByteArray := (include_str "packed/word53.txt").toUTF8
theorem optimal53 : Optimal 53 := sound 53 (by decide) b53 (by native_decide)
#print axioms optimal53

private def b59 : ByteArray := (include_str "packed/word59.txt").toUTF8
theorem optimal59 : Optimal 59 := sound 59 (by decide) b59 (by native_decide)
#print axioms optimal59

private def b61 : ByteArray := (include_str "packed/word61.txt").toUTF8
theorem optimal61 : Optimal 61 := sound 61 (by decide) b61 (by native_decide)
#print axioms optimal61

private def b67 : ByteArray := (include_str "packed/word67.txt").toUTF8
theorem optimal67 : Optimal 67 := sound 67 (by decide) b67 (by native_decide)
#print axioms optimal67

private def b71 : ByteArray := (include_str "packed/word71.txt").toUTF8
theorem optimal71 : Optimal 71 := sound 71 (by decide) b71 (by native_decide)
#print axioms optimal71

private def b73 : ByteArray := (include_str "packed/word73.txt").toUTF8
theorem optimal73 : Optimal 73 := sound 73 (by decide) b73 (by native_decide)
#print axioms optimal73

end DBWord
