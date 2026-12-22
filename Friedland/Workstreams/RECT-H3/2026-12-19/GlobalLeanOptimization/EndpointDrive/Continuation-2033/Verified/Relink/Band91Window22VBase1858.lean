import BandW22Donor1858FastRead
import Band91ContiguousSupport1858
import Band91SingleOldStep1858
import Band91Arm48NativeKernel1818
import Band91Arm49NativeKernel1818
import Band91Arm50NativeKernel1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

def band91W22OldReader1858 : Matrix (Fin 35) (Fin 0) (ZMod 1009) := 0

def band91W22Slot1858 : Fin 0 ⊕ (Fin 3 × Fin 11) ≃ Fin 33 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
def band91W22Fresh1858 (a : Fin 3) : Matrix (Fin 35) (Fin 11) (ZMod 1009) := if a.val=0 then nArm481818 else if a.val=1 then nArm491818 else nArm501818
def band91W22Weight1858 (a : Fin 3) : ZMod 1009 := if a.val=0 then 94 else if a.val=1 then 574 else 504
def band91W22OldWeight1858 : ZMod 1009 := 0
def band91W22V1858 : Matrix (Fin 35) (Fin 33) (ZMod 1009) := fun i j =>
  band91V1858 band91W22OldReader1858 band91W22Fresh1858 band91W22OldWeight1858 band91W22Weight1858 i (band91W22Slot1858.symm j)
abbrev band91W22Pick1858 := band91FreshLabel1858 48 3 (by decide)
theorem band91W22Support1858 : ∀ k : Fin 91, k ≠ 0 → (k.val < 48 ∨ 51 ≤ k.val) →
    raw91seed1.coordZ bandW22Donor1858FastLabel k = 0 := by
  have h : ∀ k : Fin 91, k ≠ 0 → (k.val < 48 ∨ 51 ≤ k.val) →
      (raw91seed1.coordZ bandW22Donor1858FastLabel k).val = 0 := by decide +kernel
  intro k hne ho
  exact ZMod.val_injective 1009 (h k hne ho)
theorem band91W22WeightRead1858 : ∀ a : Fin 3,
    raw91seed1.coordZ bandW22Donor1858FastLabel (band91W22Pick1858 a) = band91W22Weight1858 a := by
  have h : ∀ a : Fin 3,
      (raw91seed1.coordZ bandW22Donor1858FastLabel (band91W22Pick1858 a)).val = (band91W22Weight1858 a).val := by decide +kernel
  intro a
  exact ZMod.val_injective 1009 (h a)
theorem band91W22OldWeightRead1858 : raw91seed1.coordZ bandW22Donor1858FastLabel (0 : Fin 91) = band91W22OldWeight1858 := by
  have h : (raw91seed1.coordZ bandW22Donor1858FastLabel (0 : Fin 91)).val = (band91W22OldWeight1858).val := by decide +kernel
  exact ZMod.val_injective 1009 h

#print axioms band91W22Support1858
#print axioms band91W22WeightRead1858
#print axioms band91W22OldWeightRead1858
end RectangularH3.LowDeficit.BAND
