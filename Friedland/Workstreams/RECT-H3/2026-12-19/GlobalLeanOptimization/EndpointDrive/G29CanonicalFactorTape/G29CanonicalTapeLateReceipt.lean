import G29RowTile1A1090B1012M8N46Numeric
import G29CanonicalLowerTape1
import G29CanonicalUpperTape1
import G29PivotFixtures

namespace RectangularH3.External.G29
open Multi1A1090B1012M8N46
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 12000

theorem canonical_late_lower (i : Fin 8) : canonicalLowerTape1 (ri i) = ltape i := by
  have h : ∀ i, canonicalLowerTape1 (ri i) = ltape i := by decide +kernel
  exact h i
theorem canonical_late_upper (j : Fin 46) : canonicalUpperTape1 (cj j) = utape j := by
  have h : ∀ j, canonicalUpperTape1 (cj j) = utape j := by decide +kernel
  exact h j
theorem canonical_late_L_support :
    ∀ i : Fin 8, ltape i < 2^(10*((ri i).val+1)) ∧ digit (ltape i) (ri i).val = 1 := by
  decide +kernel
theorem canonical_late_U_support :
    ∀ j : Fin 46, utape j < 2^(10*((cj j).val+1)) ∧
    digit (utape j) (cj j).val = pivotDiag01 1 (cj j) := by decide +kernel

#print axioms canonical_late_lower
#print axioms canonical_late_upper
#print axioms canonical_late_L_support
#print axioms canonical_late_U_support
end RectangularH3.External.G29
