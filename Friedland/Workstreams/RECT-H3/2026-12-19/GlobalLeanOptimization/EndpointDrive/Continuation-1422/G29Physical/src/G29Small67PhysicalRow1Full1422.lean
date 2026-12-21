import G29Small67Tail0
import Mathlib.Data.List.Sort

namespace RectangularH3.External.G29.Small67.Bank0
open RectangularH3.Krylov
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

def physicalSortedRow1Full1422 : List (Fin remain) :=
  ((tailCols 1).filter fun j => exactScaledNat 1 j != 0).insertionSort (· ≤ ·)

/-- One physically computed row of the unchanged 670 exactScaled,
compared to the literal second word from the pinned A0 tape. -/
theorem bank0_phys_packed_row1_1422 :
    (sortedNZ 1).length ≤ 16 ∧ packedActual 1 = 0x7607663d1d8ce8753491d25e03bd380ee0503a3960abd2029e4b0a4c901a3e9067d9018eff060 := by
  have hs : physicalSortedRow1Full1422 = sortedNZ 1 :=
    (List.mergeSort_eq_insertionSort (· ≤ ·) _).symm
  have hh :
      physicalSortedRow1Full1422.length ≤ 16 ∧
      pack22 (physicalSortedRow1Full1422.map fun j => (j.val,exactScaledNat 1 j)) = 0x7607663d1d8ce8753491d25e03bd380ee0503a3960abd2029e4b0a4c901a3e9067d9018eff060 := by
    decide +kernel
  simpa only [hs, packedActual] using hh

#print axioms bank0_phys_packed_row1_1422
end
end RectangularH3.External.G29.Small67.Bank0
