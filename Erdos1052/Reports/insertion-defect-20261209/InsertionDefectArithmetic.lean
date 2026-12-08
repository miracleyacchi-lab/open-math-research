import Mathlib

namespace ResearchVerification.Erdos1052

/-- Transport of the lower defect threshold through an unchanged ancestor. -/
theorem insertion_defect_transport (M d t : ℤ)
    (hM : 2 ≤ M) (ht : 1 ≤ t) (hd : t - 1 ≤ d) :
    t - 1 ≤ M * d - (t - 1) := by
  have h := mul_nonneg (show 0 ≤ M - 2 by omega) (show 0 ≤ d by omega)
  nlinarith

/-- The source cofactor excludes an all-safe edit sequence. -/
theorem insertion_cofactor_obstruction (C T D : ℤ)
    (hC : 1 < C) (hT : 1 < T) (hD : T - 1 ≤ D) :
    C * D ≠ T - 1 := by
  have h := mul_nonneg (show 0 ≤ C - 2 by omega) (show 0 ≤ D by omega)
  intro he
  nlinarith

#print axioms insertion_defect_transport
#print axioms insertion_cofactor_obstruction

end ResearchVerification.Erdos1052
