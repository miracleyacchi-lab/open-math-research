import Band91Window31OldReader1858
import BandW31Donor1858FastRead
import Band91ContiguousSupport1858
import Band91SingleOldStep1858
import Band91Arm68NativeKernel1818
import Band91Arm69NativeKernel1818
import BandW31Physical1858Fast1858
import BandW31Kernel1858Data

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W31Slot1858 : Fin 4 ⊕ (Fin 2 × Fin 11) ≃ Fin 26 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
def band91W31Fresh1858 (a : Fin 2) : Matrix (Fin 35) (Fin 11) (ZMod 1009) := if a.val=0 then nArm681818 else nArm691818
def band91W31Weight1858 (a : Fin 2) : ZMod 1009 := if a.val=0 then 719 else 479
def band91W31OldWeight1858 : ZMod 1009 := 473
def band91W31V1858 : Matrix (Fin 35) (Fin 26) (ZMod 1009) := fun i j =>
  band91V1858 band91W31OldReader1858 band91W31Fresh1858 band91W31OldWeight1858 band91W31Weight1858 i (band91W31Slot1858.symm j)
abbrev band91W31Pick1858 := band91FreshLabel1858 68 2 (by decide)
theorem band91W31Support1858 : ∀ k : Fin 91, k ≠ 67 → (k.val < 68 ∨ 70 ≤ k.val) →
    raw91seed1.coordZ bandW31Donor1858FastLabel k = 0 := by
  have h : ∀ k : Fin 91, k ≠ 67 → (k.val < 68 ∨ 70 ≤ k.val) →
      (raw91seed1.coordZ bandW31Donor1858FastLabel k).val = 0 := by decide +kernel
  intro k hne ho
  exact ZMod.val_injective 1009 (h k hne ho)
theorem band91W31WeightRead1858 : ∀ a : Fin 2,
    raw91seed1.coordZ bandW31Donor1858FastLabel (band91W31Pick1858 a) = band91W31Weight1858 a := by
  have h : ∀ a : Fin 2,
      (raw91seed1.coordZ bandW31Donor1858FastLabel (band91W31Pick1858 a)).val = (band91W31Weight1858 a).val := by decide +kernel
  intro a
  exact ZMod.val_injective 1009 (h a)
theorem band91W31OldWeightRead1858 : raw91seed1.coordZ bandW31Donor1858FastLabel (67 : Fin 91) = band91W31OldWeight1858 := by
  have h : (raw91seed1.coordZ bandW31Donor1858FastLabel (67 : Fin 91)).val = (band91W31OldWeight1858).val := by decide +kernel
  exact ZMod.val_injective 1009 h


set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W31VRows01858 : ∀ (i : Fin 35) (j : Fin 26),
    (BandW31Physical1858B ⟨0+i.val,by have := i.isLt;omega⟩ j : ZMod 1009) = band91W31V1858 ⟨0+i.val,by have := i.isLt;omega⟩ j := by
  have h : ∀ (i : Fin 35) (j : Fin 26), ((BandW31Physical1858B ⟨0+i.val,by have := i.isLt;omega⟩ j : ZMod 1009)).val = (band91W31V1858 ⟨0+i.val,by have := i.isLt;omega⟩ j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)


theorem band91W31VExact1858 (i : Fin 35) (j : Fin 26) :
    (BandW31Physical1858B i j : ZMod 1009) = band91W31V1858 i j := by
  let q : Fin 35 := ⟨i.val-0,by omega⟩
  have hq : (⟨0+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
    apply Fin.ext
    dsimp [q]
    omega
  rw [←hq]
  exact band91W31VRows01858 q j

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W31CLiterals1858 : ∀ (i : Fin 24) (j : Fin 26), BandW31Physical1858R i j = BandW31Norm1858B i j := by
  decide +kernel

theorem band91W31CPhysical1858 :
    band91ArmMatrix1818 bandW31Donor1858FastLabel * band91W31V1858 = BandW31Norm1858C := by
  ext i j
  have hA (k : Fin 35) : (BandW31Physical1858A i k : ZMod 1009) = band91ArmMatrix1818 bandW31Donor1858FastLabel i k :=
    bandW31Donor1858FastRead i k
  have hC : (BandW31Physical1858R i j : ZMod 1009) = BandW31Norm1858C i j :=
    congrArg (fun n : Nat => (n : ZMod 1009)) (band91W31CLiterals1858 i j)
  exact (Matrix.mul_apply (M:=band91ArmMatrix1818 bandW31Donor1858FastLabel) (N:=band91W31V1858) (i:=i) (k:=j)).trans
    ((by simpa only [hA,band91W31VExact1858] using BandW31Physical1858Exact i j :
      (∑ k : Fin 35, band91ArmMatrix1818 bandW31Donor1858FastLabel i k * band91W31V1858 k j) =
        (BandW31Physical1858R i j : ZMod 1009)).trans hC)

#print axioms band91W31Support1858
#print axioms band91W31WeightRead1858
#print axioms band91W31OldWeightRead1858
#print axioms band91W31VRows01858
#print axioms band91W31CPhysical1858
end RectangularH3.LowDeficit.BAND
