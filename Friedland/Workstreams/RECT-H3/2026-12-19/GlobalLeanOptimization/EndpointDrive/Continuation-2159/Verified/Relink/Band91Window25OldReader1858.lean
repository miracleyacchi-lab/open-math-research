import Band91Window24Carry1858
import BandW25Read541858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W25OldReader1858 : Matrix (Fin 35) (Fin 5) (ZMod 1009) :=
  fun i j => (BandW25Read541858R i j : ZMod 1009)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W25OldReader1858A : ∀ (i : Fin 35) (j : Fin 11),
    (BandW25Read541858A i j : ZMod 1009) = nArm541818 i j := by
  intro i j
  rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W25OldReader1858B : ∀ (i : Fin 11) (j : Fin 5),
    (BandW25Read541858B i j : ZMod 1009) =
      BandW24Norm1858Kernel (band91W24Slot1858 (.inr (1,i))) j := by
  have h : ∀ (i : Fin 11) (j : Fin 5), ((BandW25Read541858B i j : ZMod 1009)).val =
      (BandW24Norm1858Kernel (band91W24Slot1858 (.inr (1,i))) j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)

theorem band91W25OldReader1858Actual : band91W25OldReader1858 = band91W24Post1858 54 := by
  ext i j
  have e := BandW25Read541858Exact i j
  exact (show (band91W25OldReader1858 i j : ZMod 1009) = (BandW25Read541858R i j : ZMod 1009) from rfl).trans
    ((by simpa only [band91W25OldReader1858A,band91W25OldReader1858B] using e.symm :
      (BandW25Read541858R i j : ZMod 1009) = ∑ q : Fin 11, nArm541818 i q *
        BandW24Norm1858Kernel (band91W24Slot1858 (.inr (1,q))) j).trans
      (Matrix.mul_apply (M:=nArm541818) (N:=BandW24Norm1858Kernel.submatrix
        (fun q => band91W24Slot1858 (.inr (1,q))) id) (i:=i) (k:=j)).symm)

#print axioms band91W25OldReader1858Actual
end RectangularH3.LowDeficit.BAND
