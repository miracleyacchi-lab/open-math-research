import BandWindow1LiteralSliceData0941
namespace RectangularH3.LowDeficit.BAND
open Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- Free-coordinate identity for a small block of the original fresh slice. -/
theorem win1_slice4_free_rows_0_2_1015 (i : Fin 3) (j : Fin 10) :
    win1SliceK0941 1 (win0SliceSplit (.inr ⟨0+i.val,by have := i.isLt; omega⟩)) j =
      (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009))
        ⟨0+i.val,by have := i.isLt; omega⟩ j := by
  rw [Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> rfl

#print axioms win1_slice4_free_rows_0_2_1015
end RectangularH3.LowDeficit.BAND
