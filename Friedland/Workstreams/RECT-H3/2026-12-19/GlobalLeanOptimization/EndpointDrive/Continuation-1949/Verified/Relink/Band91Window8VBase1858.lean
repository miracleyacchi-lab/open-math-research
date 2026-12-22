import Band91Window8OldReader1858
import BandW8Donor1858FastRead
import Band91ContiguousSupport1858
import Band91SingleOldStep1858
import Band91Arm18NativeKernel1818
import Band91Arm19NativeKernel1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W8Slot1858 : Fin 6 ⊕ (Fin 2 × Fin 11) ≃ Fin 28 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
def band91W8Fresh1858 (a : Fin 2) : Matrix (Fin 35) (Fin 11) (ZMod 1009) := if a.val=0 then nArm181818 else nArm191818
def band91W8Weight1858 (a : Fin 2) : ZMod 1009 := if a.val=0 then 825 else 811
def band91W8OldWeight1858 : ZMod 1009 := 894
def band91W8V1858 : Matrix (Fin 35) (Fin 28) (ZMod 1009) := fun i j =>
  band91V1858 band91W8OldReader1858 band91W8Fresh1858 band91W8OldWeight1858 band91W8Weight1858 i (band91W8Slot1858.symm j)
abbrev band91W8Pick1858 := band91FreshLabel1858 18 2 (by decide)
theorem band91W8Support1858 : ∀ k : Fin 91, k ≠ 17 → (k.val < 18 ∨ 20 ≤ k.val) →
    raw91seed1.coordZ bandW8Donor1858FastLabel k = 0 := by
  have h : ∀ k : Fin 91, k ≠ 17 → (k.val < 18 ∨ 20 ≤ k.val) →
      (raw91seed1.coordZ bandW8Donor1858FastLabel k).val = 0 := by decide +kernel
  intro k hne ho
  exact ZMod.val_injective 1009 (h k hne ho)
theorem band91W8WeightRead1858 : ∀ a : Fin 2,
    raw91seed1.coordZ bandW8Donor1858FastLabel (band91W8Pick1858 a) = band91W8Weight1858 a := by
  have h : ∀ a : Fin 2,
      (raw91seed1.coordZ bandW8Donor1858FastLabel (band91W8Pick1858 a)).val = (band91W8Weight1858 a).val := by decide +kernel
  intro a
  exact ZMod.val_injective 1009 (h a)
theorem band91W8OldWeightRead1858 : raw91seed1.coordZ bandW8Donor1858FastLabel (17 : Fin 91) = band91W8OldWeight1858 := by
  have h : (raw91seed1.coordZ bandW8Donor1858FastLabel (17 : Fin 91)).val = (band91W8OldWeight1858).val := by decide +kernel
  exact ZMod.val_injective 1009 h

#print axioms band91W8Support1858
#print axioms band91W8WeightRead1858
#print axioms band91W8OldWeightRead1858
end RectangularH3.LowDeficit.BAND
