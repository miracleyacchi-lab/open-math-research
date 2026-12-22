import Band91Window14OldReader1858
import BandW14Donor1858FastRead
import Band91ContiguousSupport1858
import Band91SingleOldStep1858
import Band91Arm31NativeKernel1818
import Band91Arm32NativeKernel1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W14Slot1858 : Fin 5 ⊕ (Fin 2 × Fin 11) ≃ Fin 27 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
def band91W14Fresh1858 (a : Fin 2) : Matrix (Fin 35) (Fin 11) (ZMod 1009) := if a.val=0 then nArm311818 else nArm321818
def band91W14Weight1858 (a : Fin 2) : ZMod 1009 := if a.val=0 then 440 else 615
def band91W14OldWeight1858 : ZMod 1009 := 710
def band91W14V1858 : Matrix (Fin 35) (Fin 27) (ZMod 1009) := fun i j =>
  band91V1858 band91W14OldReader1858 band91W14Fresh1858 band91W14OldWeight1858 band91W14Weight1858 i (band91W14Slot1858.symm j)
abbrev band91W14Pick1858 := band91FreshLabel1858 31 2 (by decide)
theorem band91W14Support1858 : ∀ k : Fin 91, k ≠ 30 → (k.val < 31 ∨ 33 ≤ k.val) →
    raw91seed1.coordZ bandW14Donor1858FastLabel k = 0 := by
  have h : ∀ k : Fin 91, k ≠ 30 → (k.val < 31 ∨ 33 ≤ k.val) →
      (raw91seed1.coordZ bandW14Donor1858FastLabel k).val = 0 := by decide +kernel
  intro k hne ho
  exact ZMod.val_injective 1009 (h k hne ho)
theorem band91W14WeightRead1858 : ∀ a : Fin 2,
    raw91seed1.coordZ bandW14Donor1858FastLabel (band91W14Pick1858 a) = band91W14Weight1858 a := by
  have h : ∀ a : Fin 2,
      (raw91seed1.coordZ bandW14Donor1858FastLabel (band91W14Pick1858 a)).val = (band91W14Weight1858 a).val := by decide +kernel
  intro a
  exact ZMod.val_injective 1009 (h a)
theorem band91W14OldWeightRead1858 : raw91seed1.coordZ bandW14Donor1858FastLabel (30 : Fin 91) = band91W14OldWeight1858 := by
  have h : (raw91seed1.coordZ bandW14Donor1858FastLabel (30 : Fin 91)).val = (band91W14OldWeight1858).val := by decide +kernel
  exact ZMod.val_injective 1009 h

#print axioms band91W14Support1858
#print axioms band91W14WeightRead1858
#print axioms band91W14OldWeightRead1858
end RectangularH3.LowDeficit.BAND
