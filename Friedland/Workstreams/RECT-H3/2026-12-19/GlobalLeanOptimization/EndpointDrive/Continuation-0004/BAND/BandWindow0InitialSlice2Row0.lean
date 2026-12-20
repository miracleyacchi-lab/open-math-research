import BandWindow0InitialSliceData
namespace RectangularH3.LowDeficit.BAND
open Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxRecDepth 22000
set_option maxHeartbeats 20000000

/-- Original initial slice 2, actual retained arm row 0. -/
theorem win0_slice2_actual_row0 (j : Fin 34) :
    win0SlicePhysical 2 0 j = win0SliceA 2 0 j := by
  rw [win0_slice_matrix_explicit]
  fin_cases j <;> decide +kernel

theorem win0_slice2_AN_row0 (j : Fin 10) :
    (win0SliceA 2 * win0K 2) 0 j = 0 := by
  fin_cases j <;> decide +kernel

theorem win0_slice2_LA_row0 (j : Fin 24) :
    (win0SliceL 2 * win0SliceA 2) 0 (win0SliceSplit (.inl j)) =
      (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) 0 j := by
  fin_cases j <;> decide +kernel

#print axioms win0_slice2_actual_row0
#print axioms win0_slice2_AN_row0
#print axioms win0_slice2_LA_row0
end RectangularH3.LowDeficit.BAND
