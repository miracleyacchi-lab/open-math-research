import Band91Window11Carry1858
import BandW12Read261858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W12OldReader1858 : Matrix (Fin 35) (Fin 9) (ZMod 1009) :=
  fun i j => (BandW12Read261858R i j : ZMod 1009)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W12OldReader1858A : ∀ (i : Fin 35) (j : Fin 11),
    (BandW12Read261858A i j : ZMod 1009) = nArm261818 i j := by
  intro i j
  rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W12OldReader1858B : ∀ (i : Fin 11) (j : Fin 9),
    (BandW12Read261858B i j : ZMod 1009) =
      BandW11Norm1858Kernel (band91W11Slot1858 (.inr (2,i))) j := by
  have h : ∀ (i : Fin 11) (j : Fin 9), ((BandW12Read261858B i j : ZMod 1009)).val =
      (BandW11Norm1858Kernel (band91W11Slot1858 (.inr (2,i))) j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)

theorem band91W12OldReader1858Actual : band91W12OldReader1858 = band91W11Post1858 26 := by
  ext i j
  have e := BandW12Read261858Exact i j
  exact (show (band91W12OldReader1858 i j : ZMod 1009) = (BandW12Read261858R i j : ZMod 1009) from rfl).trans
    ((by simpa only [band91W12OldReader1858A,band91W12OldReader1858B] using e.symm :
      (BandW12Read261858R i j : ZMod 1009) = ∑ q : Fin 11, nArm261818 i q *
        BandW11Norm1858Kernel (band91W11Slot1858 (.inr (2,q))) j).trans
      (Matrix.mul_apply (M:=nArm261818) (N:=BandW11Norm1858Kernel.submatrix
        (fun q => band91W11Slot1858 (.inr (2,q))) id) (i:=i) (k:=j)).symm)

#print axioms band91W12OldReader1858Actual
end RectangularH3.LowDeficit.BAND
