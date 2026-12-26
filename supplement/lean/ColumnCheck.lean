import Std

/- Executable check of the 19 saved sequences for 5 ≤ p ≤ 73 (case II).
   This computes the checks in Lean. It does not prove their correctness.
   From the directory containing run.py:
     python -B run.py ColumnCheck
-/

namespace ColumnCheck

def primes : Array Nat := Id.run do
  let mut ps := #[]
  for p in [5:74] do
    if (List.range' 2 (p-2)).all (fun f => p % f != 0) then
      ps := ps.push p
  return ps

-- Match precisely the NPY v1.0 headers in this corpus, including the
-- little-endian header length of 118 bytes, dimensions and padding.
-- The byte range check below excludes negative signed int8 values too.
def header (n : Nat) (dtype : String) : ByteArray :=
  let magic : ByteArray := ⟨#[147,78,85,77,80,89,1,0,118,0]⟩
  let s := "{'descr': '|" ++ dtype ++ "', 'fortran_order': False, 'shape': (" ++
    toString n ++ ",), }"
  let spaces := String.ofList (List.replicate (117 - s.utf8ByteSize) ' ')
  magic ++ (s ++ spaces ++ "\n").toUTF8

def decode (p : Nat) (raw : ByteArray) : Except String ByteArray := do
  let n := p^3
  if raw.size != 128+n then throw s!"wrong file size {raw.size}"
  let h := raw.extract 0 128
  if h != header n "u1" && h != header n "i1" then throw "unexpected NPY header"
  return raw.extract 128 raw.size

def windows (p : Nat) (w : ByteArray) : Except String Unit := do
  let n := w.size
  if n != p^3 then throw "wrong length"
  let mut freq := Array.replicate p 0
  for i in [:n] do
    let x := w[i]!.toNat
    if x >= p then throw s!"invalid symbol at {i}"
    freq := freq.set! x (freq[x]! + 1)
  if !freq.all (· == p*p) then throw "incorrect symbol frequencies"
  let mut seen := Array.replicate n false
  for i in [:n] do
    let a := w[i]!.toNat
    let b := w[(i+1) % n]!.toNat
    let c := w[(i+2) % n]!.toNat
    let key := (a*p+b)*p+c
    if seen[key]! then throw s!"repeated cyclic triple ({a},{b},{c}) at {i}"
    seen := seen.set! key true
  if seen.contains false then throw "missing cyclic triple"

-- For ordered (a,b) compute the largest prefix count difference a minus b.
-- The empty prefix contributes 0. Bit b in hits_j[a] records an upward
-- step to difference j. The first passage to j>0 occurs on such a step.
def peak (hits₁ hits₂ hits₃ : Array Nat) (a b : Nat) : Nat :=
  if hits₃[a]!.testBit b then 3
  else if hits₂[a]!.testBit b then 2
  else if hits₁[a]!.testBit b then 1
  else 0

-- Requires the range and total frequency checks in windows.
def discrepancy (p : Nat) (w : ByteArray) : Except String Nat := do
  let mut counts := Array.replicate p 0
  -- level[k+3] is the set of symbols occurring k times so far. The three
  -- leading empty sets represent negative k. Nat masks support p > 64.
  let mut level := (Array.replicate (p*p+4) 0).set! 3 ((1 <<< p) - 1)
  let mut hits₁ := Array.replicate p 0
  let mut hits₂ := Array.replicate p 0
  let mut hits₃ := Array.replicate p 0
  for i in [:w.size] do
    let x := w[i]!.toNat
    let c := counts[x]!
    let bit := (1 : Nat) <<< x
    -- x moves from c to c+1. For each b≠x, a new difference j means
    -- count[b] = c+1-j, hence index c+4-j. Remove x before recording.
    level := level.set! (c+3) (level[c+3]! ^^^ bit)
    level := level.set! (c+4) (level[c+4]! ||| bit)
    counts := counts.set! x (c+1)
    if level[c]! != 0 then throw s!"prefix difference reaches 4 at {i+1}"
    hits₁ := hits₁.set! x (hits₁[x]! ||| level[c+3]!)
    hits₂ := hits₂.set! x (hits₂[x]! ||| level[c+2]!)
    hits₃ := hits₃.set! x (hits₃[x]! ||| level[c+1]!)
  -- Equal totals give zero net change around the circle. For each pair
  -- the largest cyclic difference equals max(prefix) - min(prefix).
  let mut d := 0
  for a in [:p] do
    for b in [a+1:p] do
      let best := peak hits₁ hits₂ hits₃ a b + peak hits₁ hits₂ hits₃ b a
      d := max d best
  return d

def check (p : Nat) (raw : ByteArray) : Except String Nat := do
  let w ← decode p raw
  windows p w
  let d ← discrepancy p w
  if d != 3 then throw s!"expected discrepancy 3, got {d}"
  return d

def run (dir : System.FilePath) : IO Unit := do
  let ps := primes
  if ps.size != 19 then throw (IO.userError "unexpected prime count")
  let files := (← dir.readDir).filter fun e =>
    e.fileName.startsWith "seq_" && e.fileName.endsWith ".npy"
  if files.size != ps.size then throw (IO.userError s!"found {files.size} sequence files")
  let mut total := 0
  for p in ps do
    let name := s!"seq_{p}.npy"
    if !files.any (·.fileName == name) then throw (IO.userError s!"missing {name}")
    let raw ← IO.FS.readBinFile (dir / name)
    let d ← IO.ofExcept <| (check p raw).mapError (fun e => s!"{name}: {e}")
    total := total + p^3
    IO.println s!"OK p={p} windows={p^3} perSymbol={p*p} D={d}"
  IO.println s!"PASS {ps.size} sequences, {total} cyclic windows"

end ColumnCheck

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: --run ColumnCheck.lean <small-directory>")
  ColumnCheck.run dir
