import BandWindow0InitialSliceData
namespace RectangularH3.LowDeficit.BAND
open Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxRecDepth 22000
set_option maxHeartbeats 20000000

/-- Original initial slice 0, actual retained arm row 1. -/
theorem win0_slice0_actual_row1 (j : Fin 34) :
    win0SlicePhysical 0 1 j = win0SliceA 0 1 j := by
  rw [win0_slice_matrix_explicit]
  fin_cases j <;> decide +kernel

theorem win0_slice0_AN_row1 (j : Fin 10) :
    (win0SliceA 0 * win0K 0) 1 j = 0 := by
  fin_cases j <;> decide +kernel

theorem win0_slice0_LA_row1 (j : Fin 24) :
    (win0SliceL 0 * win0SliceA 0) 1 (win0SliceSplit (.inl j)) =
      (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) 1 j := by
  fin_cases j <;> decide +kernel

#print axioms win0_slice0_actual_row1
#print axioms win0_slice0_AN_row1
#print axioms win0_slice0_LA_row1
end RectangularH3.LowDeficit.BAND
