import BandWindow1Slice3Row11Cols0To101000
import BandWindow1Slice3Row11Cols11To201000
import BandWindow1Slice3SparseRow11_0941
import BandWindow1Slice3Row11Cols24To331000
namespace RectangularH3.LowDeficit.BAND
set_option maxRecDepth 2800
set_option maxHeartbeats 1000000

theorem win1_slice3_actual_row11_all_1000 (j : Fin 34) :
    pilotLiteralSlicePhysical0941 (win1FreshSlice0941 0) 11 j = win1SliceA0941 0 11 j := by
  have hj := j.isLt
  by_cases h0 : j.val<11
  · let k : Fin 11 := ⟨j.val-0,by omega⟩
    have e : (⟨0+k.val,by have := k.isLt; omega⟩ : Fin 34) = j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    simpa only [e] using win1_slice3_actual_row11_cols_0_10_1000 k
  by_cases h11 : j.val<21
  · let k : Fin 10 := ⟨j.val-11,by omega⟩
    have e : (⟨11+k.val,by have := k.isLt; omega⟩ : Fin 34) = j := by
      apply Fin.ext
      change 11+(j.val-11)=j.val
      omega
    simpa only [e] using win1_slice3_actual_row11_cols_11_20_1000 k
  by_cases h21 : j.val<24
  · let k : Fin 3 := ⟨j.val-21,by omega⟩
    have e : (⟨21+k.val,by have := k.isLt; omega⟩ : Fin 34) = j := by
      apply Fin.ext
      change 21+(j.val-21)=j.val
      omega
    simpa only [e] using win1_slice3_actual_row11_cols21_23_0941 k
  · let k : Fin 10 := ⟨j.val-24,by omega⟩
    have e : (⟨24+k.val,by have := k.isLt; omega⟩ : Fin 34) = j := by
      apply Fin.ext
      change 24+(j.val-24)=j.val
      omega
    simpa only [e] using win1_slice3_actual_row11_cols_24_33_1000 k

#print axioms win1_slice3_actual_row11_all_1000
end RectangularH3.LowDeficit.BAND
