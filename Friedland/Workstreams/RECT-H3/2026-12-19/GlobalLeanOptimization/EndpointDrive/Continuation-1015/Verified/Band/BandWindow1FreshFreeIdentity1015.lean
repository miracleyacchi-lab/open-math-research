import BandWindow1Slice3FreeFull1015
import BandWindow1Slice4Free0To21015
import BandWindow1Slice4Free3To51015
import BandWindow1Slice4Free6To81015
import BandWindow1Slice4Free9To91015
import BandWindow0To1LiteralSliceConsume0941
namespace RectangularH3.LowDeficit.BAND
open Matrix
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000


private theorem win1_slice4_free_all_1015 :
    (win1SliceK0941 (1 : Fin 2)).submatrix (fun j => win0SliceSplit (.inr j)) id =
      (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) := by
  apply Matrix.ext
  intro i j
  change win1SliceK0941 1 (win0SliceSplit (.inr i)) j = (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) i j
  have hi := i.isLt
  by_cases h0 : i.val < 3
  · let k : Fin 3 := ⟨i.val-0,by omega⟩
    have e : (⟨0+k.val,by have := k.isLt; omega⟩ : Fin 10) = i := by
      apply Fin.ext
      change 0+(i.val-0)=i.val
      omega
    exact (congrArg (fun t : Fin 10 =>
      win1SliceK0941 1 (win0SliceSplit (.inr t)) j =
        (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) t j) e).mp (win1_slice4_free_rows_0_2_1015 k j)
  by_cases h3 : i.val < 6
  · let k : Fin 3 := ⟨i.val-3,by omega⟩
    have e : (⟨3+k.val,by have := k.isLt; omega⟩ : Fin 10) = i := by
      apply Fin.ext
      change 3+(i.val-3)=i.val
      omega
    exact (congrArg (fun t : Fin 10 =>
      win1SliceK0941 1 (win0SliceSplit (.inr t)) j =
        (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) t j) e).mp (win1_slice4_free_rows_3_5_1015 k j)
  by_cases h6 : i.val < 9
  · let k : Fin 3 := ⟨i.val-6,by omega⟩
    have e : (⟨6+k.val,by have := k.isLt; omega⟩ : Fin 10) = i := by
      apply Fin.ext
      change 6+(i.val-6)=i.val
      omega
    exact (congrArg (fun t : Fin 10 =>
      win1SliceK0941 1 (win0SliceSplit (.inr t)) j =
        (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) t j) e).mp (win1_slice4_free_rows_6_8_1015 k j)
  · let k : Fin 1 := ⟨i.val-9,by omega⟩
    have e : (⟨9+k.val,by have := k.isLt; omega⟩ : Fin 10) = i := by
      apply Fin.ext
      change 9+(i.val-9)=i.val
      omega
    exact (congrArg (fun t : Fin 10 =>
      win1SliceK0941 1 (win0SliceSplit (.inr t)) j =
        (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) t j) e).mp (win1_slice4_free_rows_9_9_1015 k j)

theorem win1_freshSliceFreeIdentity1015 (s : Fin 2) :
    (win1SliceK0941 s).submatrix (fun j => win0SliceSplit (.inr j)) id =
      (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) := by
  fin_cases s
  · exact win1_slice3_free_all_1015
  · exact win1_slice4_free_all_1015

/-- The free-coordinate clause has now been supplied for the two literal
fresh kernels; the physical A, AN and pivot receipts remain explicit. -/
theorem win1_fresh_slice_reconstruct_1015 (s : Fin 2)
    (hA : pilotLiteralSlicePhysical0941 (win1FreshSlice0941 s) = win1SliceA0941 s)
    (hN : win1SliceA0941 s * win1SliceK0941 s = 0)
    (hL : (win1SliceL0941 s * win1SliceA0941 s).submatrix id
      (fun j => win0SliceSplit (.inl j)) = 1)
    (v : Fin 34 → ZMod 1009)
    (hv : (pilotLiteralSlicePhysical0941 (win1FreshSlice0941 s)).mulVec v = 0) :
    (win1SliceK0941 s).mulVec (fun j => v (win0SliceSplit (.inr j))) = v :=
  win1_fresh_slice_reconstruct_0941 s hA hN (win1_freshSliceFreeIdentity1015 s) hL v hv

#print axioms win1_freshSliceFreeIdentity1015
#print axioms win1_fresh_slice_reconstruct_1015
end RectangularH3.LowDeficit.BAND
