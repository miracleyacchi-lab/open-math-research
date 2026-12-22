import Band91Window38Carry1858
import BandW39Read851858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W39OldReader1858 : Matrix (Fin 35) (Fin 10) (ZMod 1009) :=
  fun i j => (BandW39Read851858R i j : ZMod 1009)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W39OldReader1858A : ∀ (i : Fin 35) (j : Fin 11),
    (BandW39Read851858A i j : ZMod 1009) = nArm851818 i j := by
  intro i j
  rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W39OldReader1858B : ∀ (i : Fin 11) (j : Fin 10),
    (BandW39Read851858B i j : ZMod 1009) =
      BandW38Norm1858Kernel (band91W38Slot1858 (.inr (2,i))) j := by
  have h : ∀ (i : Fin 11) (j : Fin 10), ((BandW39Read851858B i j : ZMod 1009)).val =
      (BandW38Norm1858Kernel (band91W38Slot1858 (.inr (2,i))) j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)

theorem band91W39OldReader1858Actual : band91W39OldReader1858 = band91W38Post1858 85 := by
  ext i j
  have e := BandW39Read851858Exact i j
  exact (show (band91W39OldReader1858 i j : ZMod 1009) = (BandW39Read851858R i j : ZMod 1009) from rfl).trans
    ((by simpa only [band91W39OldReader1858A,band91W39OldReader1858B] using e.symm :
      (BandW39Read851858R i j : ZMod 1009) = ∑ q : Fin 11, nArm851818 i q *
        BandW38Norm1858Kernel (band91W38Slot1858 (.inr (2,q))) j).trans
      (Matrix.mul_apply (M:=nArm851818) (N:=BandW38Norm1858Kernel.submatrix
        (fun q => band91W38Slot1858 (.inr (2,q))) id) (i:=i) (k:=j)).symm)

#print axioms band91W39OldReader1858Actual
end RectangularH3.LowDeficit.BAND
