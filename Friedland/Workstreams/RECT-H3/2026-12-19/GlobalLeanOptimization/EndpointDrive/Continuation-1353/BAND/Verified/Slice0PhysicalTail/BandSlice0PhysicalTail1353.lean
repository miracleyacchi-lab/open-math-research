import BandWindow0InitialSliceData
import BandWindow0PhysicalSparseTailCore0916

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 11000
set_option maxHeartbeats 3600000

private def row (off : Fin 2) : Fin 24 := ⟨10+off.val,by omega⟩

/-- Both physical tail rows of the earliest original slice are supported
on the actual free interval. No full N expansion, AN, or rank claim. -/
theorem initial_slice0_physical_tail1353 (off : Fin 2) (j : Fin 34) :
    win0SlicePhysical 0 (row off) j = win0SliceA 0 (row off) j := by
  rw [win0_slice_matrix_explicit]
  change win0CSmallForm (win0SliceX 0) (win0SliceY 0) pairPilotN
      (⟨10+off.val,by omega⟩ : Fin 24) j = _
  rw [band_pureC_tail_arm_interval]
  fin_cases off <;> fin_cases j <;> rfl

#print axioms initial_slice0_physical_tail1353
end RectangularH3.LowDeficit.BAND
