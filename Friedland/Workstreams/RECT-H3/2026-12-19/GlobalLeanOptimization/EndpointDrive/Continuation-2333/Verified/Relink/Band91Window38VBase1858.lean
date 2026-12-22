import Band91Window38OldReader1858
import BandW38Donor1858FastRead
import Band91ContiguousSupport1858
import Band91SingleOldStep1858
import Band91Arm83NativeKernel1818
import Band91Arm84NativeKernel1818
import Band91Arm85NativeKernel1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W38Slot1858 : Fin 1 ⊕ (Fin 3 × Fin 11) ≃ Fin 34 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
def band91W38Fresh1858 (a : Fin 3) : Matrix (Fin 35) (Fin 11) (ZMod 1009) := if a.val=0 then nArm831818 else if a.val=1 then nArm841818 else nArm851818
def band91W38Weight1858 (a : Fin 3) : ZMod 1009 := if a.val=0 then 624 else if a.val=1 then 118 else 3
def band91W38OldWeight1858 : ZMod 1009 := 902
def band91W38V1858 : Matrix (Fin 35) (Fin 34) (ZMod 1009) := fun i j =>
  band91V1858 band91W38OldReader1858 band91W38Fresh1858 band91W38OldWeight1858 band91W38Weight1858 i (band91W38Slot1858.symm j)
abbrev band91W38Pick1858 := band91FreshLabel1858 83 3 (by decide)
theorem band91W38Support1858 : ∀ k : Fin 91, k ≠ 82 → (k.val < 83 ∨ 86 ≤ k.val) →
    raw91seed1.coordZ bandW38Donor1858FastLabel k = 0 := by
  have h : ∀ k : Fin 91, k ≠ 82 → (k.val < 83 ∨ 86 ≤ k.val) →
      (raw91seed1.coordZ bandW38Donor1858FastLabel k).val = 0 := by decide +kernel
  intro k hne ho
  exact ZMod.val_injective 1009 (h k hne ho)
theorem band91W38WeightRead1858 : ∀ a : Fin 3,
    raw91seed1.coordZ bandW38Donor1858FastLabel (band91W38Pick1858 a) = band91W38Weight1858 a := by
  have h : ∀ a : Fin 3,
      (raw91seed1.coordZ bandW38Donor1858FastLabel (band91W38Pick1858 a)).val = (band91W38Weight1858 a).val := by decide +kernel
  intro a
  exact ZMod.val_injective 1009 (h a)
theorem band91W38OldWeightRead1858 : raw91seed1.coordZ bandW38Donor1858FastLabel (82 : Fin 91) = band91W38OldWeight1858 := by
  have h : (raw91seed1.coordZ bandW38Donor1858FastLabel (82 : Fin 91)).val = (band91W38OldWeight1858).val := by decide +kernel
  exact ZMod.val_injective 1009 h

#print axioms band91W38Support1858
#print axioms band91W38WeightRead1858
#print axioms band91W38OldWeightRead1858
end RectangularH3.LowDeficit.BAND
