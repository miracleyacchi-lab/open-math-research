import G29Small67Tail0
import Mathlib.Data.List.Sort

namespace RectangularH3.External.G29.Small67.Bank0
open RectangularH3.Krylov
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

def physicalSortedRow0Pilot1353 : List (Fin remain) :=
  ((tailCols 0).filter fun j => exactScaledNat 0 j != 0).insertionSort (· ≤ ·)

/-- One physically computed row of the unchanged 670 exactScaled,
compared to the literal first word from the pinned A0 tape. -/
theorem bank0_phys_packed_row0_1353 :
    (sortedNZ 0).length ≤ 16 ∧ packedActual 0 = 0x55077a191d9eb4754231d1db8587df15a3005619a152b641b8cd068d20192ce05f := by
  have hs : physicalSortedRow0Pilot1353 = sortedNZ 0 :=
    (List.mergeSort_eq_insertionSort (· ≤ ·) _).symm
  have hh :
      physicalSortedRow0Pilot1353.length ≤ 16 ∧
      pack22 (physicalSortedRow0Pilot1353.map fun j => (j.val,exactScaledNat 0 j)) = 0x55077a191d9eb4754231d1db8587df15a3005619a152b641b8cd068d20192ce05f := by
    decide +kernel
  simpa only [hs, packedActual] using hh

#print axioms bank0_phys_packed_row0_1353
end
end RectangularH3.External.G29.Small67.Bank0
