import BandWindow0SparseCW11Col00925
import BandWindow0SparseCW11Cols1To30925
import BandWindow0SparseCW11Cols4To60941
import BandWindow0SparseCW11Cols7To90941
import BandWindow0SparseCW11Col100925
import BandWindow0SparseCW11Cols11To130941
import BandWindow0SparseCW11Cols14To160941
import BandWindow0SparseCW11Cols17To190941
import BandWindow0SparseCW11Col200925
import BandWindow0SparseCW11Cols21To230941
import BandWindow0SparseCW11Cols24To260941
import BandWindow0SparseCW11Cols27To290941
namespace RectangularH3.LowDeficit.BAND
set_option maxRecDepth 2800
set_option maxHeartbeats 1000000

/-- Actual BAND window 0 row 11, using each individually certified physical coefficient exactly once. -/
theorem win0_actual_CW11_all_0941 (j : Fin 30) :
    win0Physical win0K 11 j = win0A 11 j := by
  have hj := j.isLt
  by_cases h0 : j.val=0
  · have e : j = (0:Fin 30) := Fin.ext h0
    rw [e]
    exact win0_actual_CW11_col0_0925
  by_cases h1 : j.val<4
  · let k : Fin 3 := ⟨j.val-1,by omega⟩
    have e : (⟨1+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 1+(j.val-1)=j.val
      omega
    simpa only [e] using win0_actual_CW11_cols_1_3_0925 k
  by_cases h4 : j.val<7
  · let k : Fin 3 := ⟨j.val-4,by omega⟩
    have e : (⟨4+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 4+(j.val-4)=j.val
      omega
    simpa only [e] using win0_actual_CW11_cols_4_6_0941 k
  by_cases h7 : j.val<10
  · let k : Fin 3 := ⟨j.val-7,by omega⟩
    have e : (⟨7+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 7+(j.val-7)=j.val
      omega
    simpa only [e] using win0_actual_CW11_cols_7_9_0941 k
  by_cases h10 : j.val=10
  · have e : j = (10:Fin 30) := Fin.ext h10
    rw [e]
    exact win0_actual_CW11_col10_0925
  by_cases h11 : j.val<14
  · let k : Fin 3 := ⟨j.val-11,by omega⟩
    have e : (⟨11+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 11+(j.val-11)=j.val
      omega
    simpa only [e] using win0_actual_CW11_cols_11_13_0941 k
  by_cases h14 : j.val<17
  · let k : Fin 3 := ⟨j.val-14,by omega⟩
    have e : (⟨14+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 14+(j.val-14)=j.val
      omega
    simpa only [e] using win0_actual_CW11_cols_14_16_0941 k
  by_cases h17 : j.val<20
  · let k : Fin 3 := ⟨j.val-17,by omega⟩
    have e : (⟨17+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 17+(j.val-17)=j.val
      omega
    simpa only [e] using win0_actual_CW11_cols_17_19_0941 k
  by_cases h20 : j.val=20
  · have e : j = (20:Fin 30) := Fin.ext h20
    rw [e]
    exact win0_actual_CW11_col20_0925
  by_cases h21 : j.val<24
  · let k : Fin 3 := ⟨j.val-21,by omega⟩
    have e : (⟨21+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 21+(j.val-21)=j.val
      omega
    simpa only [e] using win0_actual_CW11_cols_21_23_0941 k
  by_cases h24 : j.val<27
  · let k : Fin 3 := ⟨j.val-24,by omega⟩
    have e : (⟨24+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 24+(j.val-24)=j.val
      omega
    simpa only [e] using win0_actual_CW11_cols_24_26_0941 k
  · let k : Fin 3 := ⟨j.val-27,by omega⟩
    have e : (⟨27+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 27+(j.val-27)=j.val
      omega
    simpa only [e] using win0_actual_CW11_cols_27_29_0941 k

#print axioms win0_actual_CW11_all_0941
end RectangularH3.LowDeficit.BAND
