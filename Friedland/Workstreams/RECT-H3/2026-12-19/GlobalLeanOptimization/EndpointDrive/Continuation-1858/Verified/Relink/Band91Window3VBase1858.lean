import Band91Window3OldReader1858
import BandW3Donor1858FastRead
import Band91ContiguousSupport1858
import Band91SingleOldStep1858
import Band91Arm7NativeKernel1818
import Band91Arm8NativeKernel1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W3Slot1858 : Fin 5 ⊕ (Fin 2 × Fin 11) ≃ Fin 27 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
def band91W3Fresh1858 (a : Fin 2) : Matrix (Fin 35) (Fin 11) (ZMod 1009) := if a.val=0 then nArm71818 else nArm81818
def band91W3Weight1858 (a : Fin 2) : ZMod 1009 := if a.val=0 then 290 else 217
def band91W3OldWeight1858 : ZMod 1009 := 22
def band91W3V1858 : Matrix (Fin 35) (Fin 27) (ZMod 1009) := fun i j =>
  band91V1858 band91W3OldReader1858 band91W3Fresh1858 band91W3OldWeight1858 band91W3Weight1858 i (band91W3Slot1858.symm j)
abbrev band91W3Pick1858 := band91FreshLabel1858 7 2 (by decide)
theorem band91W3Support1858 : ∀ k : Fin 91, k ≠ 6 → (k.val < 7 ∨ 9 ≤ k.val) →
    raw91seed1.coordZ bandW3Donor1858FastLabel k = 0 := by
  have h : ∀ k : Fin 91, k ≠ 6 → (k.val < 7 ∨ 9 ≤ k.val) →
      (raw91seed1.coordZ bandW3Donor1858FastLabel k).val = 0 := by decide +kernel
  intro k hne ho
  exact ZMod.val_injective 1009 (h k hne ho)
theorem band91W3WeightRead1858 : ∀ a : Fin 2,
    raw91seed1.coordZ bandW3Donor1858FastLabel (band91W3Pick1858 a) = band91W3Weight1858 a := by
  have h : ∀ a : Fin 2,
      (raw91seed1.coordZ bandW3Donor1858FastLabel (band91W3Pick1858 a)).val = (band91W3Weight1858 a).val := by decide +kernel
  intro a
  exact ZMod.val_injective 1009 (h a)
theorem band91W3OldWeightRead1858 : raw91seed1.coordZ bandW3Donor1858FastLabel (6 : Fin 91) = band91W3OldWeight1858 := by
  have h : (raw91seed1.coordZ bandW3Donor1858FastLabel (6 : Fin 91)).val = (band91W3OldWeight1858).val := by decide +kernel
  exact ZMod.val_injective 1009 h

#print axioms band91W3Support1858
#print axioms band91W3WeightRead1858
#print axioms band91W3OldWeightRead1858
end RectangularH3.LowDeficit.BAND
