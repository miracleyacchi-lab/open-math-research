import Band91Window30Carry1858
import BandW31Read671858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W31OldReader1858 : Matrix (Fin 35) (Fin 4) (ZMod 1009) :=
  fun i j => (BandW31Read671858R i j : ZMod 1009)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W31OldReader1858A : ∀ (i : Fin 35) (j : Fin 11),
    (BandW31Read671858A i j : ZMod 1009) = nArm671818 i j := by
  intro i j
  rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W31OldReader1858B : ∀ (i : Fin 11) (j : Fin 4),
    (BandW31Read671858B i j : ZMod 1009) =
      BandW30Norm1858Kernel (band91W30Slot1858 (.inr (1,i))) j := by
  have h : ∀ (i : Fin 11) (j : Fin 4), ((BandW31Read671858B i j : ZMod 1009)).val =
      (BandW30Norm1858Kernel (band91W30Slot1858 (.inr (1,i))) j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)

theorem band91W31OldReader1858Actual : band91W31OldReader1858 = band91W30Post1858 67 := by
  ext i j
  have e := BandW31Read671858Exact i j
  exact (show (band91W31OldReader1858 i j : ZMod 1009) = (BandW31Read671858R i j : ZMod 1009) from rfl).trans
    ((by simpa only [band91W31OldReader1858A,band91W31OldReader1858B] using e.symm :
      (BandW31Read671858R i j : ZMod 1009) = ∑ q : Fin 11, nArm671818 i q *
        BandW30Norm1858Kernel (band91W30Slot1858 (.inr (1,q))) j).trans
      (Matrix.mul_apply (M:=nArm671818) (N:=BandW30Norm1858Kernel.submatrix
        (fun q => band91W30Slot1858 (.inr (1,q))) id) (i:=i) (k:=j)).symm)

#print axioms band91W31OldReader1858Actual
end RectangularH3.LowDeficit.BAND
