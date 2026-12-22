import Band91Window13Carry1858
import BandW14Read301858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W14OldReader1858 : Matrix (Fin 35) (Fin 5) (ZMod 1009) :=
  fun i j => (BandW14Read301858R i j : ZMod 1009)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W14OldReader1858A : ∀ (i : Fin 35) (j : Fin 11),
    (BandW14Read301858A i j : ZMod 1009) = nArm301818 i j := by
  intro i j
  rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W14OldReader1858B : ∀ (i : Fin 11) (j : Fin 5),
    (BandW14Read301858B i j : ZMod 1009) =
      BandW13Norm1858Kernel (band91W13Slot1858 (.inr (1,i))) j := by
  have h : ∀ (i : Fin 11) (j : Fin 5), ((BandW14Read301858B i j : ZMod 1009)).val =
      (BandW13Norm1858Kernel (band91W13Slot1858 (.inr (1,i))) j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)

theorem band91W14OldReader1858Actual : band91W14OldReader1858 = band91W13Post1858 30 := by
  ext i j
  have e := BandW14Read301858Exact i j
  exact (show (band91W14OldReader1858 i j : ZMod 1009) = (BandW14Read301858R i j : ZMod 1009) from rfl).trans
    ((by simpa only [band91W14OldReader1858A,band91W14OldReader1858B] using e.symm :
      (BandW14Read301858R i j : ZMod 1009) = ∑ q : Fin 11, nArm301818 i q *
        BandW13Norm1858Kernel (band91W13Slot1858 (.inr (1,q))) j).trans
      (Matrix.mul_apply (M:=nArm301818) (N:=BandW13Norm1858Kernel.submatrix
        (fun q => band91W13Slot1858 (.inr (1,q))) id) (i:=i) (k:=j)).symm)

#print axioms band91W14OldReader1858Actual
end RectangularH3.LowDeficit.BAND
