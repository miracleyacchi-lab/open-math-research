import BandWindow1Slice3Free0To21015
import BandWindow1Slice3Free3To51015
import BandWindow1Slice3Free6To81015
import BandWindow1Slice3Free9To91015
namespace RectangularH3.LowDeficit.BAND
open Matrix
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000


theorem win1_slice3_free_all_1015 :
    (win1SliceK0941 (0 : Fin 2)).submatrix (fun j => win0SliceSplit (.inr j)) id =
      (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) := by
  apply Matrix.ext
  intro i j
  change win1SliceK0941 0 (win0SliceSplit (.inr i)) j = (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) i j
  have hi := i.isLt
  by_cases h0 : i.val < 3
  · let k : Fin 3 := ⟨i.val-0,by omega⟩
    have e : (⟨0+k.val,by have := k.isLt; omega⟩ : Fin 10) = i := by
      apply Fin.ext
      change 0+(i.val-0)=i.val
      omega
    exact (congrArg (fun t : Fin 10 =>
      win1SliceK0941 0 (win0SliceSplit (.inr t)) j =
        (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) t j) e).mp (win1_slice3_free_rows_0_2_1015 k j)
  by_cases h3 : i.val < 6
  · let k : Fin 3 := ⟨i.val-3,by omega⟩
    have e : (⟨3+k.val,by have := k.isLt; omega⟩ : Fin 10) = i := by
      apply Fin.ext
      change 3+(i.val-3)=i.val
      omega
    exact (congrArg (fun t : Fin 10 =>
      win1SliceK0941 0 (win0SliceSplit (.inr t)) j =
        (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) t j) e).mp (win1_slice3_free_rows_3_5_1015 k j)
  by_cases h6 : i.val < 9
  · let k : Fin 3 := ⟨i.val-6,by omega⟩
    have e : (⟨6+k.val,by have := k.isLt; omega⟩ : Fin 10) = i := by
      apply Fin.ext
      change 6+(i.val-6)=i.val
      omega
    exact (congrArg (fun t : Fin 10 =>
      win1SliceK0941 0 (win0SliceSplit (.inr t)) j =
        (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) t j) e).mp (win1_slice3_free_rows_6_8_1015 k j)
  · let k : Fin 1 := ⟨i.val-9,by omega⟩
    have e : (⟨9+k.val,by have := k.isLt; omega⟩ : Fin 10) = i := by
      apply Fin.ext
      change 9+(i.val-9)=i.val
      omega
    exact (congrArg (fun t : Fin 10 =>
      win1SliceK0941 0 (win0SliceSplit (.inr t)) j =
        (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) t j) e).mp (win1_slice3_free_rows_9_9_1015 k j)

#print axioms win1_slice3_free_all_1015
end RectangularH3.LowDeficit.BAND
