import Band91SingleOldStep1858
import BandW1Donor1858Data
import BandW1Reader21858Physical
import Band91Arm3NativeKernel1818
import Band91Arm4NativeKernel1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W1Slot1858 : Fin 9 ⊕ (Fin 2 × Fin 11) ≃ Fin 31 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def band91W1Fresh1858 (a : Fin 2) : Matrix (Fin 35) (Fin 11) (ZMod 1009) :=
  if a.val = 0 then nArm31818 else nArm41818

def band91W1Weight1858 (a : Fin 2) : ZMod 1009 := if a.val = 0 then 333 else 117

def band91W1V1858 : Matrix (Fin 35) (Fin 31) (ZMod 1009) := fun i j =>
  band91V1858 window1OldReader21858 band91W1Fresh1858 330 band91W1Weight1858 i (band91W1Slot1858.symm j)

def band91W1Pick1858 (i : Fin 2) : Fin 91 := ⟨3+i.val,by have := i.isLt; omega⟩

theorem band91W1Support1858 : ∀ k : Fin 91,
    k.val ≠ 2 → k.val ≠ 3 → k.val ≠ 4 →
    raw91seed1.coordZ bandW1Donor1858Label k = 0 := by
  have h : ∀ k : Fin 91, k.val ≠ 2 → k.val ≠ 3 → k.val ≠ 4 →
      (raw91seed1.coordZ bandW1Donor1858Label k).val = 0 := by decide +kernel
  intro k h2 h3 h4
  exact ZMod.val_injective 1009 (h k h2 h3 h4)

theorem band91W1Weights1858 :
    raw91seed1.coordZ bandW1Donor1858Label (2 : Fin 91) = 330 ∧
    raw91seed1.coordZ bandW1Donor1858Label (3 : Fin 91) = 333 ∧
    raw91seed1.coordZ bandW1Donor1858Label (4 : Fin 91) = 117 := by
  have h : (raw91seed1.coordZ bandW1Donor1858Label (2 : Fin 91)).val = 330 ∧
      (raw91seed1.coordZ bandW1Donor1858Label (3 : Fin 91)).val = 333 ∧
      (raw91seed1.coordZ bandW1Donor1858Label (4 : Fin 91)).val = 117 := by decide +kernel
  exact ⟨ZMod.val_injective 1009 h.1, ZMod.val_injective 1009 h.2.1, ZMod.val_injective 1009 h.2.2⟩

#print axioms band91W1Support1858
#print axioms band91W1Weights1858
end RectangularH3.LowDeficit.BAND
