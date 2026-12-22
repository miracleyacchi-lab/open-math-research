import Band91Window20Carry1858
import BandW21Read451858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W21OldReader1858 : Matrix (Fin 35) (Fin 2) (ZMod 1009) :=
  fun i j => (BandW21Read451858R i j : ZMod 1009)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W21OldReader1858A : ∀ (i : Fin 35) (j : Fin 11),
    (BandW21Read451858A i j : ZMod 1009) = nArm451818 i j := by
  intro i j
  rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W21OldReader1858B : ∀ (i : Fin 11) (j : Fin 2),
    (BandW21Read451858B i j : ZMod 1009) =
      BandW20Norm1858Kernel (band91W20Slot1858 (.inr (1,i))) j := by
  have h : ∀ (i : Fin 11) (j : Fin 2), ((BandW21Read451858B i j : ZMod 1009)).val =
      (BandW20Norm1858Kernel (band91W20Slot1858 (.inr (1,i))) j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)

theorem band91W21OldReader1858Actual : band91W21OldReader1858 = band91W20Post1858 45 := by
  ext i j
  have e := BandW21Read451858Exact i j
  exact (show (band91W21OldReader1858 i j : ZMod 1009) = (BandW21Read451858R i j : ZMod 1009) from rfl).trans
    ((by simpa only [band91W21OldReader1858A,band91W21OldReader1858B] using e.symm :
      (BandW21Read451858R i j : ZMod 1009) = ∑ q : Fin 11, nArm451818 i q *
        BandW20Norm1858Kernel (band91W20Slot1858 (.inr (1,q))) j).trans
      (Matrix.mul_apply (M:=nArm451818) (N:=BandW20Norm1858Kernel.submatrix
        (fun q => band91W20Slot1858 (.inr (1,q))) id) (i:=i) (k:=j)).symm)

#print axioms band91W21OldReader1858Actual
end RectangularH3.LowDeficit.BAND
