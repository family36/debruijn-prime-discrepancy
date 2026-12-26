import CertLogic

/-!
The six concrete checks use native_decide, so they trust Lean's compiled
evaluation (see the #print axioms reports). The general mathematical
implications are separate from this numerical step. The packing script is
only a witness generator, and no correctness assumption on it is needed.

See supplement/README.md for the build and table checks.
-/

namespace DBCert

private def digit (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then b[i].toNat - 33 else 0

-- Three bytes per entry, big-endian radix 94. Return zero outside each column.
private def column (b : ByteArray) (offset len i : Nat) : Nat :=
  if i < len then
    let k := 3 * (offset + i)
    (digit b k * 94 + digit b (k+1)) * 94 + digit b (k+2)
  else 0

private def unpack (p m : Nat) (s : String) : Tables :=
  let b := s.toUTF8
  { d := column b 0 p
    inv := column b p p
    c := column b (2*p) (p+1)
    t := column b (3*p+1) m
    j := column b (3*p+1+m) p
    e := column b (4*p+1+m) p
    m := m }

def tab547 : Tables := unpack 547 39 (include_str "packed/547.txt")
theorem checked547 : check 547 tab547 = true := by native_decide
#print axioms checked547

def tab757 : Tables := unpack 757 84 (include_str "packed/757.txt")
theorem checked757 : check 757 tab757 = true := by native_decide
#print axioms checked757

def tab1093 : Tables := unpack 1093 156 (include_str "packed/1093.txt")
theorem checked1093 : check 1093 tab1093 = true := by native_decide
#print axioms checked1093

def tab3851 : Tables := unpack 3851 350 (include_str "packed/3851.txt")
theorem checked3851 : check 3851 tab3851 = true := by native_decide
#print axioms checked3851

def tab4561 : Tables := unpack 4561 304 (include_str "packed/4561.txt")
theorem checked4561 : check 4561 tab4561 = true := by native_decide
#print axioms checked4561

def tab797161 : Tables := unpack 797161 61320 (include_str "packed/797161.txt")
theorem checked797161 : check 797161 tab797161 = true := by native_decide
#print axioms checked797161

end DBCert
