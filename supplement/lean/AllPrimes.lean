import JoinLarge
import WordCases
import Exceptions

/- The analytic branch has no dependency on native
evaluation. WordCases and CertInstances use compiled finite checks. -/
namespace DBFinal

open DBGoal

theorem caseII {p : ℕ} (h : p ∈ DBCoverage.middlePrimes) : Optimal p := by
  simp only [DBCoverage.middlePrimes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact DBSmall.optimal5
  · exact DBSmall.optimal7
  · exact DBWord.optimal11
  · exact DBWord.optimal13
  · exact DBWord.optimal17
  · exact DBWord.optimal19
  · exact DBWord.optimal23
  · exact DBWord.optimal29
  · exact DBWord.optimal31
  · exact DBWord.optimal37
  · exact DBWord.optimal41
  · exact DBWord.optimal43
  · exact DBWord.optimal47
  · exact DBWord.optimal53
  · exact DBWord.optimal59
  · exact DBWord.optimal61
  · exact DBWord.optimal67
  · exact DBWord.optimal71
  · exact DBWord.optimal73

/-- For every prime alphabet size p there is a cyclic word of length
p³ whose length-three windows exhaust the triples without repetition,
and every cyclic interval has pairwise count differences at most three.
For every such de Bruijn word, any uniform upper bound is at least three. -/
theorem all_primes : ∀ p : ℕ, p.Prime → Optimal p := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rcases DBCoverage.four_cases hp with (rfl | rfl) | ⟨_, _, h⟩ | ⟨h, ho⟩ | h
  · exact DBSmall.optimal2
  · exact DBSmall.optimal3
  · exact caseII h
  · exact DBJoin.caseIII_optimal h ho
  · exact DBFinite.caseIV hp h

example : AllPrimes := all_primes

#print DBGoal.Optimal
#print DBGoal.AtMost
#print DBGoal.DeBruijn
#print DBGoal.window
#print DBGoal.count
#check all_primes
#print axioms DBCoverage.four_cases
#print axioms DBJoin.caseIII_optimal
#print axioms DBPrefix.sound
#print axioms DBWord.windows_sound
#print axioms DBCert.optimal_of_check
#print axioms all_primes
end DBFinal
