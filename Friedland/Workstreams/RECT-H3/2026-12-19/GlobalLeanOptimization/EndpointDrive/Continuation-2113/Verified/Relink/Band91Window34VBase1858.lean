import Band91Window34OldReader1858
import BandW34Donor1858FastRead
import Band91ContiguousSupport1858
import Band91SingleOldStep1858
import Band91Arm75NativeKernel1818
import Band91Arm76NativeKernel1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W34Slot1858 : Fin 9 ⊕ (Fin 2 × Fin 11) ≃ Fin 31 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
def band91W34Fresh1858 (a : Fin 2) : Matrix (Fin 35) (Fin 11) (ZMod 1009) := if a.val=0 then nArm751818 else nArm761818
def band91W34Weight1858 (a : Fin 2) : ZMod 1009 := if a.val=0 then 360 else 37
def band91W34OldWeight1858 : ZMod 1009 := 75
def band91W34V1858 : Matrix (Fin 35) (Fin 31) (ZMod 1009) := fun i j =>
  band91V1858 band91W34OldReader1858 band91W34Fresh1858 band91W34OldWeight1858 band91W34Weight1858 i (band91W34Slot1858.symm j)
abbrev band91W34Pick1858 := band91FreshLabel1858 75 2 (by decide)
theorem band91W34Support1858 : ∀ k : Fin 91, k ≠ 74 → (k.val < 75 ∨ 77 ≤ k.val) →
    raw91seed1.coordZ bandW34Donor1858FastLabel k = 0 := by
  have h : ∀ k : Fin 91, k ≠ 74 → (k.val < 75 ∨ 77 ≤ k.val) →
      (raw91seed1.coordZ bandW34Donor1858FastLabel k).val = 0 := by decide +kernel
  intro k hne ho
  exact ZMod.val_injective 1009 (h k hne ho)
theorem band91W34WeightRead1858 : ∀ a : Fin 2,
    raw91seed1.coordZ bandW34Donor1858FastLabel (band91W34Pick1858 a) = band91W34Weight1858 a := by
  have h : ∀ a : Fin 2,
      (raw91seed1.coordZ bandW34Donor1858FastLabel (band91W34Pick1858 a)).val = (band91W34Weight1858 a).val := by decide +kernel
  intro a
  exact ZMod.val_injective 1009 (h a)
theorem band91W34OldWeightRead1858 : raw91seed1.coordZ bandW34Donor1858FastLabel (74 : Fin 91) = band91W34OldWeight1858 := by
  have h : (raw91seed1.coordZ bandW34Donor1858FastLabel (74 : Fin 91)).val = (band91W34OldWeight1858).val := by decide +kernel
  exact ZMod.val_injective 1009 h

#print axioms band91W34Support1858
#print axioms band91W34WeightRead1858
#print axioms band91W34OldWeightRead1858
end RectangularH3.LowDeficit.BAND
