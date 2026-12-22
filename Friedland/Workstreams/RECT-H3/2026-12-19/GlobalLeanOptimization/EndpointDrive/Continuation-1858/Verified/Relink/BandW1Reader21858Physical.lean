import BandW1Reader21858Exact1858
import Band91Window0ActualCarry1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def window1OldReader21858 : Matrix (Fin 35) (Fin 9) (ZMod 1009) :=
  fun i j => (BandW1Reader21858R i j : ZMod 1009)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem window1OldReaderA21858 : ∀ (i : Fin 35) (j : Fin 11),
    (BandW1Reader21858A i j : ZMod 1009) = band91InitialReader1818 2 i j := by
  intro i j
  change (((((NArm2Words1818[i.val]! >>> (10*j.val)) % 1024) % 1009 : Nat) : ZMod 1009)) =
    (((NArm2Words1818[i.val]! >>> (10*j.val)) % 1024 : Nat) : ZMod 1009)
  rw [ZMod.natCast_mod]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem window1OldReaderB21858 : ∀ (i : Fin 11) (j : Fin 9),
    (BandW1Reader21858B i j : ZMod 1009) = window0PostSelect1818 2 i j := by
  have h : ∀ (i : Fin 11) (j : Fin 9), BandW1Reader21858B i j =
      (window0BWords1818[(finProdFinEquiv ((2 : Fin 3),i) : Fin 33).val]! >>> (10*j.val)) % 1024 := by
    decide +kernel
  intro i j
  exact congrArg (fun n : Nat => (n : ZMod 1009)) (h i j)

theorem window1OldReaderPhysical21858 :
    window1OldReader21858 = window0PostReader1818 2 := by
  ext i j
  have e := BandW1Reader21858Exact i j
  have hp : window0PostReader1818 2 = band91InitialReader1818 2 * window0PostSelect1818 2 := by
    unfold window0PostReader1818
    rw [dif_pos (by decide : (2 : Fin 91).val < 3)]
    have he : (⟨(2 : Fin 91).val,by decide⟩ : Fin 3) = 2 := Fin.ext rfl
    rw [he]
  rw [hp]
  exact (show (window1OldReader21858 i j : ZMod 1009) = (BandW1Reader21858R i j : ZMod 1009) from rfl).trans
    ((by simpa only [window1OldReaderA21858,window1OldReaderB21858] using e.symm :
      (BandW1Reader21858R i j : ZMod 1009) = ∑ t : Fin 11, band91InitialReader1818 2 i t * window0PostSelect1818 2 t j).trans
      (Matrix.mul_apply (M:=band91InitialReader1818 2) (N:=window0PostSelect1818 2) (i:=i) (k:=j)).symm)

#print axioms window1OldReaderA21858
#print axioms window1OldReaderB21858
#print axioms window1OldReaderPhysical21858
end RectangularH3.LowDeficit.BAND
