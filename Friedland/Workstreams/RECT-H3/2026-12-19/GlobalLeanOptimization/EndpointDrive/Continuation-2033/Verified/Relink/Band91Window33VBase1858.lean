import BandW33Donor1858FastRead
import Band91ContiguousSupport1858
import Band91SingleOldStep1858
import Band91Arm72NativeKernel1818
import Band91Arm73NativeKernel1818
import Band91Arm74NativeKernel1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

def band91W33OldReader1858 : Matrix (Fin 35) (Fin 0) (ZMod 1009) := 0

def band91W33Slot1858 : Fin 0 ⊕ (Fin 3 × Fin 11) ≃ Fin 33 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
def band91W33Fresh1858 (a : Fin 3) : Matrix (Fin 35) (Fin 11) (ZMod 1009) := if a.val=0 then nArm721818 else if a.val=1 then nArm731818 else nArm741818
def band91W33Weight1858 (a : Fin 3) : ZMod 1009 := if a.val=0 then 922 else if a.val=1 then 400 else 612
def band91W33OldWeight1858 : ZMod 1009 := 0
def band91W33V1858 : Matrix (Fin 35) (Fin 33) (ZMod 1009) := fun i j =>
  band91V1858 band91W33OldReader1858 band91W33Fresh1858 band91W33OldWeight1858 band91W33Weight1858 i (band91W33Slot1858.symm j)
abbrev band91W33Pick1858 := band91FreshLabel1858 72 3 (by decide)
theorem band91W33Support1858 : ∀ k : Fin 91, k ≠ 0 → (k.val < 72 ∨ 75 ≤ k.val) →
    raw91seed1.coordZ bandW33Donor1858FastLabel k = 0 := by
  have h : ∀ k : Fin 91, k ≠ 0 → (k.val < 72 ∨ 75 ≤ k.val) →
      (raw91seed1.coordZ bandW33Donor1858FastLabel k).val = 0 := by decide +kernel
  intro k hne ho
  exact ZMod.val_injective 1009 (h k hne ho)
theorem band91W33WeightRead1858 : ∀ a : Fin 3,
    raw91seed1.coordZ bandW33Donor1858FastLabel (band91W33Pick1858 a) = band91W33Weight1858 a := by
  have h : ∀ a : Fin 3,
      (raw91seed1.coordZ bandW33Donor1858FastLabel (band91W33Pick1858 a)).val = (band91W33Weight1858 a).val := by decide +kernel
  intro a
  exact ZMod.val_injective 1009 (h a)
theorem band91W33OldWeightRead1858 : raw91seed1.coordZ bandW33Donor1858FastLabel (0 : Fin 91) = band91W33OldWeight1858 := by
  have h : (raw91seed1.coordZ bandW33Donor1858FastLabel (0 : Fin 91)).val = (band91W33OldWeight1858).val := by decide +kernel
  exact ZMod.val_injective 1009 h

#print axioms band91W33Support1858
#print axioms band91W33WeightRead1858
#print axioms band91W33OldWeightRead1858
end RectangularH3.LowDeficit.BAND
