import Band91Window27Carry1858
import BandW28Read611858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W28OldReader1858 : Matrix (Fin 35) (Fin 10) (ZMod 1009) :=
  fun i j => (BandW28Read611858R i j : ZMod 1009)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W28OldReader1858A : ∀ (i : Fin 35) (j : Fin 11),
    (BandW28Read611858A i j : ZMod 1009) = nArm611818 i j := by
  intro i j
  rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W28OldReader1858B : ∀ (i : Fin 11) (j : Fin 10),
    (BandW28Read611858B i j : ZMod 1009) =
      BandW27Norm1858Kernel (band91W27Slot1858 (.inr (2,i))) j := by
  have h : ∀ (i : Fin 11) (j : Fin 10), ((BandW28Read611858B i j : ZMod 1009)).val =
      (BandW27Norm1858Kernel (band91W27Slot1858 (.inr (2,i))) j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)

theorem band91W28OldReader1858Actual : band91W28OldReader1858 = band91W27Post1858 61 := by
  ext i j
  have e := BandW28Read611858Exact i j
  exact (show (band91W28OldReader1858 i j : ZMod 1009) = (BandW28Read611858R i j : ZMod 1009) from rfl).trans
    ((by simpa only [band91W28OldReader1858A,band91W28OldReader1858B] using e.symm :
      (BandW28Read611858R i j : ZMod 1009) = ∑ q : Fin 11, nArm611818 i q *
        BandW27Norm1858Kernel (band91W27Slot1858 (.inr (2,q))) j).trans
      (Matrix.mul_apply (M:=nArm611818) (N:=BandW27Norm1858Kernel.submatrix
        (fun q => band91W27Slot1858 (.inr (2,q))) id) (i:=i) (k:=j)).symm)

#print axioms band91W28OldReader1858Actual
end RectangularH3.LowDeficit.BAND
