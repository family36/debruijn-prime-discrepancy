import Lean.Data.Json.Parser

/- Executable check of the raw schedule certificates. This is a computation in Lean,
   not a theorem about the certificates or their mathematical consequences.
   Run from the directory containing run.py:
     python -B run.py CertCheck
-/

namespace CertCheck

structure Cert where
  p : Nat
  times : Array Nat
  pi : Array Nat

section
open Std.Internal.Parsec Std.Internal.Parsec.String

-- Read integer tokens directly. JSON number normalization would make
-- some exponent tokens indistinguishable from literal integer tokens.
private def number : Parser Nat := do
  let neg := (← peek!) == '-'
  if neg then skip
  let n ← Lean.Json.Parser.nat
  if neg && n != 0 then fail "negative entry"
  return n

private partial def entries (acc : Array Nat) : Parser (Array Nat) := do
  let n ← number
  ws
  match ← any with
  | ']' => return acc.push n
  | ',' => ws; entries (acc.push n)
  | _ => fail "expected integer array"

private def numbers : Parser (Array Nat) := do
  skipChar '['
  ws
  if (← peek!) == ']' then
    skip
    return #[]
  entries #[]

private def object : Parser Cert := do
  ws
  skipChar '{'
  let mut p := none
  let mut times := none
  let mut pi := none
  for i in [:3] do
    if i != 0 then skipChar ','
    ws
    skipChar '"'
    let k ← Lean.Json.Parser.str
    ws
    skipChar ':'
    ws
    match k with
    | "p" =>
      if p.isSome then fail "duplicate p"
      p := some (← number)
    | "times" =>
      if times.isSome then fail "duplicate times"
      times := some (← numbers)
    | "pi" =>
      if pi.isSome then fail "duplicate pi"
      pi := some (← numbers)
    | _ => fail s!"unknown field {k}"
    ws
  skipChar '}'
  ws
  eof
  match p, times, pi with
  | some q, some t, some d => return ⟨q, t, d⟩
  | _, _, _ => fail "missing field"

def parse (s : String) := Parser.run object s
end

def prime (p : Nat) : Bool := Id.run do
  if p < 2 then return false
  for f in [2:p] do
    if f*f > p then break
    if p % f == 0 then return false
  return true

-- Divide out each factor completely, keeping only the distinct primes > 73.
def expected : Array Nat := Id.run do
  let mut ps : Array Nat := #[]
  for i in [1:16] do
    let n := 3^i - 1
    let mut rem := n
    for f in [2:n] do
      if f*f > rem then break
      if rem % f == 0 then
        if f > 73 && !ps.contains f then ps := ps.push f
        for _ in [:n] do
          if rem % f != 0 then break
          rem := rem / f
    if rem > 73 && !ps.contains rem then ps := ps.push rem
  return ps.qsort (· < ·)

def order3 (p : Nat) : Except String Nat := do
  let mut x := 1
  for i in [1:p] do
    x := 3*x % p
    if x == 1 then return i
  throw "no order found"

-- Table contains c_0 through c_p. All field operations use unbounded Nat;
-- add enough copies of p before subtraction to avoid truncation.
def offsets (p : Nat) (d : Array Nat) : Except String (Array Nat) := do
  if d.size != p then throw "wrong pi length"
  let mut seen := Array.replicate p false
  let mut cs := (Array.mkEmpty (p+1)).push 0
  let mut c := 0
  for x in d do
    if x >= p then throw s!"out of range pi value {x}"
    if seen[x]! then throw s!"duplicate pi value {x}"
    seen := seen.set! x true
    c := (3*c + 2*p - 2*x) % p
    cs := cs.push c
  if seen.contains false then throw "incomplete permutation"
  if c != 0 then throw s!"c_p = {c}"
  return cs

-- The zero orbit has index 0. Each nonzero orbit must close after ell steps.
def classes (p ell m : Nat) : Except String (Array Nat) := do
  let mut cls := Array.replicate p 0
  let mut k := 0
  for u in [1:p] do
    if cls[u]! != 0 then continue
    k := k+1
    let mut v := u
    for _ in [:ell] do
      if v == 0 || cls[v]! != 0 then throw "overlapping or short orbit"
      cls := cls.set! v k
      v := 3*v % p
    if v != u then throw "orbit does not close"
  if k != m then throw s!"found {k} nonzero classes, expected {m}"
  return cls

def negInv (p b : Nat) : Except String Nat := do
  for x in [1:p] do
    if (b*x + 1) % p == 0 then return x
  throw s!"no inverse for {b}"

def block (p a d : Nat) (rs : List Nat) : List Nat :=
  rs.map fun r => (a + 2*(a+p-d)*r) % p

abbrev Graph := Array (List Nat)

def graph (c : Cert) (cs cls : Array Nat) (m : Nat) : Except String Graph := do
  let p := c.p
  let d := c.pi
  let r₁ ← negInv p 2
  let r₂ ← negInv p 1
  let r₄ ← negInv p 3
  let mut g : Graph := Array.replicate (m+1) []
  for t in c.times do
    if t+3 >= p then throw s!"time out of range {t}"
    let x := d[t]!
    let a := d[t+1]!
    let y := d[t+3]!
    if a == x || x == y then throw s!"loop at {t}"
    let A := block p a x [0, r₁, r₂, r₁, r₄]
    let B := block p x y [0, r₁]
    if A.drop 3 != B then throw s!"ordered suffix mismatch at {t}"
    -- Cancel D_t from both multisets. Sorting preserves multiplicities.
    if A.mergeSort != (x :: a :: d[t+2]! :: B).mergeSort then
      throw s!"multiset mismatch at {t}"
    let i := cls[(a+p-cs[t]!) % p]!
    let j := cls[(x+p-cs[t+3]!) % p]!
    g := g.set! i (j :: g[i]!)
    g := g.set! j (i :: g[j]!)
  return g

def reachable (g : Graph) : Nat := Id.run do
  let mut seen := (Array.replicate g.size false).set! 0 true
  let mut stack := [0]
  let mut count := 0
  -- Mark on insertion, so every vertex is popped at most once.
  for _ in [:g.size] do
    let u :: rest := stack | break
    stack := rest
    count := count+1
    for v in g[u]! do
      if !seen[v]! then
        seen := seen.set! v true
        stack := v :: stack
  return count

def check (c : Cert) : Except String String := do
  let p := c.p
  if p < 5 || !prime p then throw "p must be prime and >= 5"
  if c.times.isEmpty then throw "empty times"
  let ell ← order3 p
  if (p-1) % ell != 0 then throw "inconsistent order"
  let m := (p-1) / ell
  let cs ← offsets p c.pi
  let cls ← classes p ell m
  let g ← graph c cs cls m
  let k := reachable g
  if k != m+1 then throw s!"disconnected: reached {k}/{m+1}"
  return s!"p={p} order={ell} m={m} times={c.times.size} reached={k}/{m+1}"

def run (dir : System.FilePath) : IO Unit := do
  let ps := expected
  IO.println s!"Expected primes: {ps}"
  let files := (← dir.readDir).filter fun e =>
    e.fileName.startsWith "cert_" && e.fileName.endsWith ".json"
  for e in files do
    if !ps.any (fun p => e.fileName == s!"cert_{p}.json") then
      throw (IO.userError s!"unexpected certificate {e.fileName}")
  for p in ps do
    let name := s!"cert_{p}.json"
    if (files.filter (·.fileName == name)).size != 1 then
      throw (IO.userError s!"expected exactly one {name}")
    let s ← IO.FS.readFile (dir / name)
    let c ← IO.ofExcept <| (parse s).mapError (fun err => s!"{name}: {err}")
    if c.p != p then throw (IO.userError s!"{name}: unexpected p={c.p}")
    let report ← IO.ofExcept <| (check c).mapError (fun err => s!"{name}: {err}")
    IO.println s!"OK {report}"
  IO.println s!"PASS {ps.size} certificates"

end CertCheck

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: --run CertCheck.lean <certs-directory>")
  CertCheck.run dir
