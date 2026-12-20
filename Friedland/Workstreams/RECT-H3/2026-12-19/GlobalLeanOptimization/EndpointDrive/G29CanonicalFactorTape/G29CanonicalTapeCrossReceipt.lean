import G29RowTile0A1050B92M4N16Numeric
import G29CanonicalLowerTape0
import G29CanonicalUpperTape0
import G29PivotFixtures

namespace RectangularH3.External.G29
open Multi0A1050B92M4N16
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 12000

theorem canonical_cross_lower (i : Fin 4) : canonicalLowerTape0 (ri i) = ltape i := by
  have h : ∀ i, canonicalLowerTape0 (ri i) = ltape i := by decide +kernel
  exact h i
theorem canonical_cross_upper (j : Fin 16) : canonicalUpperTape0 (cj j) = utape j := by
  have h : ∀ j, canonicalUpperTape0 (cj j) = utape j := by decide +kernel
  exact h j
theorem canonical_cross_L_support :
    ∀ i : Fin 4, ltape i < 2^(10*((ri i).val+1)) ∧ digit (ltape i) (ri i).val = 1 := by
  decide +kernel
theorem canonical_cross_U_support :
    ∀ j : Fin 16, utape j < 2^(10*((cj j).val+1)) ∧
    digit (utape j) (cj j).val = pivotDiag01 0 (cj j) := by decide +kernel

#print axioms canonical_cross_lower
#print axioms canonical_cross_upper
#print axioms canonical_cross_L_support
#print axioms canonical_cross_U_support
end RectangularH3.External.G29
