import BandWindow0SparseCW10Cols0To21000
import BandWindow0SparseCW10Cols3To51000
import BandWindow0SparseCW10Cols6To81000
import BandWindow0SparseCW10Cols9To111000
import BandWindow0SparseCW10Cols12To141000
import BandWindow0SparseCW10Cols15To171000
import BandWindow0SparseCW10Cols18To201000
import BandWindow0SparseCW10Cols21To231000
import BandWindow0SparseCW10Cols24To261000
import BandWindow0SparseCW10Cols27To291000
namespace RectangularH3.LowDeficit.BAND
set_option maxRecDepth 2800
set_option maxHeartbeats 1000000

/-- All 30 physical coefficients use the same window 0 row and actual matrices. -/
theorem win0_actual_CW10_all_1000 (j : Fin 30) :
    win0Physical win0K 10 j = win0A 10 j := by
  have hj := j.isLt
  by_cases h0 : j.val<3
  · let k : Fin 3 := ⟨j.val-0,by omega⟩
    have e : (⟨0+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    simpa only [e] using win0_actual_CW10_cols_0_2_1000 k
  by_cases h3 : j.val<6
  · let k : Fin 3 := ⟨j.val-3,by omega⟩
    have e : (⟨3+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 3+(j.val-3)=j.val
      omega
    simpa only [e] using win0_actual_CW10_cols_3_5_1000 k
  by_cases h6 : j.val<9
  · let k : Fin 3 := ⟨j.val-6,by omega⟩
    have e : (⟨6+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 6+(j.val-6)=j.val
      omega
    simpa only [e] using win0_actual_CW10_cols_6_8_1000 k
  by_cases h9 : j.val<12
  · let k : Fin 3 := ⟨j.val-9,by omega⟩
    have e : (⟨9+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 9+(j.val-9)=j.val
      omega
    simpa only [e] using win0_actual_CW10_cols_9_11_1000 k
  by_cases h12 : j.val<15
  · let k : Fin 3 := ⟨j.val-12,by omega⟩
    have e : (⟨12+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 12+(j.val-12)=j.val
      omega
    simpa only [e] using win0_actual_CW10_cols_12_14_1000 k
  by_cases h15 : j.val<18
  · let k : Fin 3 := ⟨j.val-15,by omega⟩
    have e : (⟨15+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 15+(j.val-15)=j.val
      omega
    simpa only [e] using win0_actual_CW10_cols_15_17_1000 k
  by_cases h18 : j.val<21
  · let k : Fin 3 := ⟨j.val-18,by omega⟩
    have e : (⟨18+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 18+(j.val-18)=j.val
      omega
    simpa only [e] using win0_actual_CW10_cols_18_20_1000 k
  by_cases h21 : j.val<24
  · let k : Fin 3 := ⟨j.val-21,by omega⟩
    have e : (⟨21+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 21+(j.val-21)=j.val
      omega
    simpa only [e] using win0_actual_CW10_cols_21_23_1000 k
  by_cases h24 : j.val<27
  · let k : Fin 3 := ⟨j.val-24,by omega⟩
    have e : (⟨24+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 24+(j.val-24)=j.val
      omega
    simpa only [e] using win0_actual_CW10_cols_24_26_1000 k
  · let k : Fin 3 := ⟨j.val-27,by omega⟩
    have e : (⟨27+k.val,by have := k.isLt; omega⟩ : Fin 30) = j := by
      apply Fin.ext
      change 27+(j.val-27)=j.val
      omega
    simpa only [e] using win0_actual_CW10_cols_27_29_1000 k

#print axioms win0_actual_CW10_all_1000
end RectangularH3.LowDeficit.BAND
