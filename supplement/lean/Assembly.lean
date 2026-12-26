import Goal
import Tour
import Small
import Small7
import Coverage

/-!
# Conditional assembly of the prime cases

The lifted graph and the compatible, connected family of walks are inputs.
The number of edges, existence of a tour, the word and both discrepancy bounds
are derived. For the prime classification, 2, 3, 5 and 7 are discharged by
the explicit words imported here. The other cases are hypotheses.
-/

namespace DBAssembly

open DBGoal

/-- A lifted graph with the walk data required by `DBTour.tour`.
The labels in `graph` already identify all edges with the triples. -/
structure LiftedCover (p : ℕ) where
  Edge : Type
  Vertex : Type
  Part : Type
  graph : Lifted p Edge Vertex
  next : Equiv.Perm Edge
  follows : ∀ e, graph.src (next e) = graph.dst e
  part : Edge → Part
  sameCycle : ∀ x y, part x = part y → next.SameCycle x y
  joined : DBTour.Joined graph.dst part

variable {p : ℕ}

/-- The edge count follows from the triple labeling alone. -/
theorem card_edges {E V : Type*} [Fintype E] (G : Lifted p E V) :
    Fintype.card E = p ^ 3 := by
  rw [Fintype.card_congr G.label]
  simp [pow_succ, Nat.mul_assoc]

/-- In a lifted cover the compatible walks can be joined into a single tour. -/
theorem LiftedCover.tour [NeZero p] (C : LiftedCover p) :
    ∃ enum : Fin (p^3) ≃ C.Edge, ∀ i, C.graph.src (enum (i+1)) = C.graph.dst (enum i) := by
  let : Fintype C.Edge := Fintype.ofEquiv _ C.graph.label.symm
  exact DBTour.tour (card_edges C.graph) C.graph.src C.graph.dst C.next C.follows
    C.part C.sameCycle C.joined

/-- Conditional on a lifted cover, for any alphabet size at least two. -/
theorem optimal_of_liftedCover (hp : 2 ≤ p) (C : LiftedCover p) : Optimal p := by
  let : NeZero p := ⟨by omega⟩
  exact optimal_of_tour C.graph hp C.tour

/-- The remaining small cases require a word, its window bijection and its discrepancy bound. -/
def HasWord (p : ℕ) : Prop :=
  ∃ _ : NeZero p, ∃ w : Word p, DeBruijn w ∧ AtMost w 3

theorem optimal_of_hasWord (hp : 2 ≤ p) (h : HasWord p) : Optimal p := by
  obtain ⟨inst, w, hw, h3⟩ := h
  exact optimal_of_word hp w hw h3

/-- Conditional on verified words for the primes 7 through 73, lifted covers
for the large-order case (Section 5) and lifted covers for the six exceptions (Section 6).
No conclusion about the existence of those inputs is assumed elsewhere. -/
theorem allPrimes_of_words7to73_and_liftedCovers
    (words : ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 73 → HasWord p)
    (large : ∀ p : ℕ, p.Prime → 73 < p → 16 ≤ orderOf (3 : ZMod p) →
      Nonempty (LiftedCover p))
    (exceptions : ∀ p ∈ DBCoverage.exceptional, Nonempty (LiftedCover p)) :
    AllPrimes := by
  intro p hp
  rcases DBCoverage.four_cases hp with (rfl | rfl) | ⟨_, h73, hm⟩ | ⟨hl, ho⟩ | he
  · exact DBSmall.optimal2
  · exact DBSmall.optimal3
  · have split : ∀ q ∈ DBCoverage.middlePrimes, q = 5 ∨ 7 ≤ q := by decide
    rcases split p hm with rfl | h7
    · exact DBSmall.optimal5
    · exact optimal_of_hasWord hp.two_le (words p hp h7 h73)
  · obtain ⟨C⟩ := large p hp hl ho
    exact optimal_of_liftedCover hp.two_le C
  · obtain ⟨C⟩ := exceptions p he
    exact optimal_of_liftedCover hp.two_le C

/-- With the imported word for 7 as well, the word hypothesis is needed only
for primes from 11 to 73. Both large-prime cover hypotheses remain open. -/
theorem allPrimes_of_words11to73_and_liftedCovers
    (words : ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 73 → HasWord p)
    (large : ∀ p : ℕ, p.Prime → 73 < p → 16 ≤ orderOf (3 : ZMod p) →
      Nonempty (LiftedCover p))
    (exceptions : ∀ p ∈ DBCoverage.exceptional, Nonempty (LiftedCover p)) :
    AllPrimes := by
  refine allPrimes_of_words7to73_and_liftedCovers ?_ large exceptions
  intro p hp h7 h73
  have split : ∀ q ∈ DBCoverage.smallPrimes, 7 ≤ q → q = 7 ∨ 11 ≤ q := by decide
  rcases split p (DBCoverage.small_iff.mpr ⟨hp, h73⟩) h7 with rfl | h11
  · exact ⟨inferInstance, DBSmall.w7, DBSmall.db7, DBSmall.bound7⟩
  · exact words p hp h11 h73

#print axioms optimal_of_liftedCover
#print axioms allPrimes_of_words11to73_and_liftedCovers

end DBAssembly
