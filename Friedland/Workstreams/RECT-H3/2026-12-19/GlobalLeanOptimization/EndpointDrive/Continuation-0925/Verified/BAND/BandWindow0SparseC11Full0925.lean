import BandWindow0SparseCells0925
import BandWindow0SparseC11Block00925
import BandWindow0SparseC11Block10925
import BandWindow0SparseC11Block20925
namespace RectangularH3.LowDeficit.BAND

theorem win0_C_read_row11_0925 (f : Fin 34) :
    win0CRead 11 f = win0CArchived 11 f := by
  by_cases hz : f.val=0
  · have e : f = (0:Fin 34) := Fin.ext hz
    rw [e]
    exact band_C11_zeroPilot_0925
  by_cases ht : f.val<11
  · let j : Fin 10 := ⟨f.val-1,by omega⟩
    have e : (⟨1+j.val,by have := j.isLt; omega⟩ : Fin 34) = f := by
      apply Fin.ext
      change 1+(f.val-1)=f.val
      omega
    simpa only [e] using band_C11_block0_0925 j
  by_cases hm : f.val<21
  · let j : Fin 10 := ⟨f.val-11,by omega⟩
    have e : (⟨11+j.val,by have := j.isLt; omega⟩ : Fin 34) = f := by
      apply Fin.ext
      change 11+(f.val-11)=f.val
      omega
    simpa only [e] using band_C11_block1_0925 j
  by_cases hs : f.val=21
  · have e : f = (21:Fin 34) := Fin.ext hs
    rw [e]
    exact band_C11_pilot_0925
  · have hf := f.isLt
    let j : Fin 12 := ⟨f.val-22,by omega⟩
    have e : (⟨22+j.val,by have := j.isLt; omega⟩ : Fin 34) = f := by
      apply Fin.ext
      change 22+(f.val-22)=f.val
      omega
    simpa only [e] using band_C11_block2_0925 j

#print axioms win0_C_read_row11_0925
end RectangularH3.LowDeficit.BAND
