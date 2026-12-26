import Width

/-! Edges indexed by a state and the position of the centre of the window. -/
namespace DBEdges

variable {p : ℕ} [Fact p.Prime]

abbrev State (p : ℕ) := ZMod p × ZMod p

def word (d : Equiv.Perm (ZMod p)) (s : State p) : List (ZMod p) :=
  DBWidth.word (d s.1) s.2

abbrev Edge (d : Equiv.Perm (ZMod p)) := Σ s : State p, Fin (word d s).length

variable {d : Equiv.Perm (ZMod p)}

def prev (e : Edge d) : ZMod p :=
  if h : 0 < e.2.val then (word d e.1)[e.2.val - 1]'(by have := e.2.isLt; omega)
  else e.1.2

def current (e : Edge d) : ZMod p := (word d e.1)[e.2.val]'e.2.isLt

def nextLetter (e : Edge d) : ZMod p :=
  if h : e.2.val + 1 < (word d e.1).length then (word d e.1)[e.2.val + 1]'h
  else 3 * e.1.2 - 2 * d e.1.1

def label (e : Edge d) : ZMod p × ZMod p × ZMod p :=
  (prev e, current e, nextLetter e)

end DBEdges
