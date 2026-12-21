import BandLiteralSliceBinding0941
import BandWindow1LiteralSliceData0941
import BandWindow0PhysicalSparseTailCore0916
namespace RectangularH3.LowDeficit.BAND
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

theorem win1_slice3_actual_row11_cols21_23_0941 (j : Fin 3) :
    pilotLiteralSlicePhysical0941 (win1FreshSlice0941 0) 11
        (⟨21+j.val,by have := j.isLt; omega⟩ : Fin 34) =
      win1SliceA0941 0 11 (⟨21+j.val,by have := j.isLt; omega⟩ : Fin 34) := by
  let X : Fin 13 → ZMod 1009 := pilot1395.coordX (3:Fin 135)
  let Y : Fin 13 → ZMod 1009 := pilot1395.coordY (3:Fin 135)
  let col : Fin 34 := ⟨21+j.val,by have := j.isLt; omega⟩
  change pilotLiteralSlicePhysical0941 (win1FreshSlice0941 0) 11 col =
    win1SliceA0941 0 11 col
  calc
    _ = win0CSmallForm X Y pairPilotN (⟨10+(1:Fin 2).val,by decide⟩ : Fin 24) col := by
      rw [pilotLiteralSlicePhysical_form_0941]
      rfl
    _ = _ := (band_pureC_tail_arm_interval X Y 1 col).trans (by
      dsimp [col,Y]
      fin_cases j <;> decide +kernel)

#print axioms win1_slice3_actual_row11_cols21_23_0941
end RectangularH3.LowDeficit.BAND
