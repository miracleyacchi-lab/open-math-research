import Band91Window19OldReader1858
import BandW19Donor1858FastRead
import Band91ContiguousSupport1858
import Band91SingleOldStep1858
import Band91Arm42NativeKernel1818
import Band91Arm43NativeKernel1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W19Slot1858 : Fin 6 ⊕ (Fin 2 × Fin 11) ≃ Fin 28 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
def band91W19Fresh1858 (a : Fin 2) : Matrix (Fin 35) (Fin 11) (ZMod 1009) := if a.val=0 then nArm421818 else nArm431818
def band91W19Weight1858 (a : Fin 2) : ZMod 1009 := if a.val=0 then 675 else 899
def band91W19OldWeight1858 : ZMod 1009 := 23
def band91W19V1858 : Matrix (Fin 35) (Fin 28) (ZMod 1009) := fun i j =>
  band91V1858 band91W19OldReader1858 band91W19Fresh1858 band91W19OldWeight1858 band91W19Weight1858 i (band91W19Slot1858.symm j)
abbrev band91W19Pick1858 := band91FreshLabel1858 42 2 (by decide)
theorem band91W19Support1858 : ∀ k : Fin 91, k ≠ 41 → (k.val < 42 ∨ 44 ≤ k.val) →
    raw91seed1.coordZ bandW19Donor1858FastLabel k = 0 := by
  have h : ∀ k : Fin 91, k ≠ 41 → (k.val < 42 ∨ 44 ≤ k.val) →
      (raw91seed1.coordZ bandW19Donor1858FastLabel k).val = 0 := by decide +kernel
  intro k hne ho
  exact ZMod.val_injective 1009 (h k hne ho)
theorem band91W19WeightRead1858 : ∀ a : Fin 2,
    raw91seed1.coordZ bandW19Donor1858FastLabel (band91W19Pick1858 a) = band91W19Weight1858 a := by
  have h : ∀ a : Fin 2,
      (raw91seed1.coordZ bandW19Donor1858FastLabel (band91W19Pick1858 a)).val = (band91W19Weight1858 a).val := by decide +kernel
  intro a
  exact ZMod.val_injective 1009 (h a)
theorem band91W19OldWeightRead1858 : raw91seed1.coordZ bandW19Donor1858FastLabel (41 : Fin 91) = band91W19OldWeight1858 := by
  have h : (raw91seed1.coordZ bandW19Donor1858FastLabel (41 : Fin 91)).val = (band91W19OldWeight1858).val := by decide +kernel
  exact ZMod.val_injective 1009 h

#print axioms band91W19Support1858
#print axioms band91W19WeightRead1858
#print axioms band91W19OldWeightRead1858
end RectangularH3.LowDeficit.BAND
