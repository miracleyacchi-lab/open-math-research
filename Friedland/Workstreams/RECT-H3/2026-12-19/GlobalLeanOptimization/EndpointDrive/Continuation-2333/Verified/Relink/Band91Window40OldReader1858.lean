import Band91Window39Carry1858
import BandW40Read871858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W40OldReader1858 : Matrix (Fin 35) (Fin 8) (ZMod 1009) :=
  fun i j => (BandW40Read871858R i j : ZMod 1009)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W40OldReader1858A : ∀ (i : Fin 35) (j : Fin 11),
    (BandW40Read871858A i j : ZMod 1009) = nArm871818 i j := by
  intro i j
  rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W40OldReader1858B : ∀ (i : Fin 11) (j : Fin 8),
    (BandW40Read871858B i j : ZMod 1009) =
      BandW39Norm1858Kernel (band91W39Slot1858 (.inr (1,i))) j := by
  have h : ∀ (i : Fin 11) (j : Fin 8), ((BandW40Read871858B i j : ZMod 1009)).val =
      (BandW39Norm1858Kernel (band91W39Slot1858 (.inr (1,i))) j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)

theorem band91W40OldReader1858Actual : band91W40OldReader1858 = band91W39Post1858 87 := by
  ext i j
  have e := BandW40Read871858Exact i j
  exact (show (band91W40OldReader1858 i j : ZMod 1009) = (BandW40Read871858R i j : ZMod 1009) from rfl).trans
    ((by simpa only [band91W40OldReader1858A,band91W40OldReader1858B] using e.symm :
      (BandW40Read871858R i j : ZMod 1009) = ∑ q : Fin 11, nArm871818 i q *
        BandW39Norm1858Kernel (band91W39Slot1858 (.inr (1,q))) j).trans
      (Matrix.mul_apply (M:=nArm871818) (N:=BandW39Norm1858Kernel.submatrix
        (fun q => band91W39Slot1858 (.inr (1,q))) id) (i:=i) (k:=j)).symm)

#print axioms band91W40OldReader1858Actual
end RectangularH3.LowDeficit.BAND
