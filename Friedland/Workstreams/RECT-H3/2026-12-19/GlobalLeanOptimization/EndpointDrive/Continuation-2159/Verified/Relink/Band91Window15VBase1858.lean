import Band91Window15OldReader1858
import BandW15Donor1858FastRead
import Band91ContiguousSupport1858
import Band91SingleOldStep1858
import Band91Arm33NativeKernel1818
import Band91Arm34NativeKernel1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W15Slot1858 : Fin 3 ⊕ (Fin 2 × Fin 11) ≃ Fin 25 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
def band91W15Fresh1858 (a : Fin 2) : Matrix (Fin 35) (Fin 11) (ZMod 1009) := if a.val=0 then nArm331818 else nArm341818
def band91W15Weight1858 (a : Fin 2) : ZMod 1009 := if a.val=0 then 220 else 391
def band91W15OldWeight1858 : ZMod 1009 := 183
def band91W15V1858 : Matrix (Fin 35) (Fin 25) (ZMod 1009) := fun i j =>
  band91V1858 band91W15OldReader1858 band91W15Fresh1858 band91W15OldWeight1858 band91W15Weight1858 i (band91W15Slot1858.symm j)
abbrev band91W15Pick1858 := band91FreshLabel1858 33 2 (by decide)
theorem band91W15Support1858 : ∀ k : Fin 91, k ≠ 32 → (k.val < 33 ∨ 35 ≤ k.val) →
    raw91seed1.coordZ bandW15Donor1858FastLabel k = 0 := by
  have h : ∀ k : Fin 91, k ≠ 32 → (k.val < 33 ∨ 35 ≤ k.val) →
      (raw91seed1.coordZ bandW15Donor1858FastLabel k).val = 0 := by decide +kernel
  intro k hne ho
  exact ZMod.val_injective 1009 (h k hne ho)
theorem band91W15WeightRead1858 : ∀ a : Fin 2,
    raw91seed1.coordZ bandW15Donor1858FastLabel (band91W15Pick1858 a) = band91W15Weight1858 a := by
  have h : ∀ a : Fin 2,
      (raw91seed1.coordZ bandW15Donor1858FastLabel (band91W15Pick1858 a)).val = (band91W15Weight1858 a).val := by decide +kernel
  intro a
  exact ZMod.val_injective 1009 (h a)
theorem band91W15OldWeightRead1858 : raw91seed1.coordZ bandW15Donor1858FastLabel (32 : Fin 91) = band91W15OldWeight1858 := by
  have h : (raw91seed1.coordZ bandW15Donor1858FastLabel (32 : Fin 91)).val = (band91W15OldWeight1858).val := by decide +kernel
  exact ZMod.val_injective 1009 h

#print axioms band91W15Support1858
#print axioms band91W15WeightRead1858
#print axioms band91W15OldWeightRead1858
end RectangularH3.LowDeficit.BAND
