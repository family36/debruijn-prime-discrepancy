import CertSound
import CertInstances
import Coverage

/- The finite computations are the only use of the compiler bridge
in this branch. In particular optimal_of_check is independent of it. -/
namespace DBFinite

theorem caseIV {p : ℕ} (hp : p.Prime) (hm : p ∈ DBCoverage.exceptional) :
    DBGoal.Optimal p := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [DBCoverage.exceptional, DBCoverage.exceptionalOrders, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact DBCert.optimal_of_check (p := 547) (by decide) DBCert.checked547
  · exact DBCert.optimal_of_check (p := 757) (by decide) DBCert.checked757
  · exact DBCert.optimal_of_check (p := 1093) (by decide) DBCert.checked1093
  · exact DBCert.optimal_of_check (p := 3851) (by decide) DBCert.checked3851
  · exact DBCert.optimal_of_check (p := 4561) (by decide) DBCert.checked4561
  · exact DBCert.optimal_of_check (p := 797161) (by decide) DBCert.checked797161

#print axioms DBCert.optimal_of_check
#print axioms caseIV
end DBFinite
