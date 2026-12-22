import Band91Window37OldReader1858
import BandW37Donor1858FastRead
import Band91ContiguousSupport1858
import Band91SingleOldStep1858
import Band91Arm81NativeKernel1818
import Band91Arm82NativeKernel1818
import BandW37Physical1858Fast1858
import BandW37Kernel1858Data

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W37Slot1858 : Fin 3 ⊕ (Fin 2 × Fin 11) ≃ Fin 25 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
def band91W37Fresh1858 (a : Fin 2) : Matrix (Fin 35) (Fin 11) (ZMod 1009) := if a.val=0 then nArm811818 else nArm821818
def band91W37Weight1858 (a : Fin 2) : ZMod 1009 := if a.val=0 then 794 else 690
def band91W37OldWeight1858 : ZMod 1009 := 781
def band91W37V1858 : Matrix (Fin 35) (Fin 25) (ZMod 1009) := fun i j =>
  band91V1858 band91W37OldReader1858 band91W37Fresh1858 band91W37OldWeight1858 band91W37Weight1858 i (band91W37Slot1858.symm j)
abbrev band91W37Pick1858 := band91FreshLabel1858 81 2 (by decide)
theorem band91W37Support1858 : ∀ k : Fin 91, k ≠ 80 → (k.val < 81 ∨ 83 ≤ k.val) →
    raw91seed1.coordZ bandW37Donor1858FastLabel k = 0 := by
  have h : ∀ k : Fin 91, k ≠ 80 → (k.val < 81 ∨ 83 ≤ k.val) →
      (raw91seed1.coordZ bandW37Donor1858FastLabel k).val = 0 := by decide +kernel
  intro k hne ho
  exact ZMod.val_injective 1009 (h k hne ho)
theorem band91W37WeightRead1858 : ∀ a : Fin 2,
    raw91seed1.coordZ bandW37Donor1858FastLabel (band91W37Pick1858 a) = band91W37Weight1858 a := by
  have h : ∀ a : Fin 2,
      (raw91seed1.coordZ bandW37Donor1858FastLabel (band91W37Pick1858 a)).val = (band91W37Weight1858 a).val := by decide +kernel
  intro a
  exact ZMod.val_injective 1009 (h a)
theorem band91W37OldWeightRead1858 : raw91seed1.coordZ bandW37Donor1858FastLabel (80 : Fin 91) = band91W37OldWeight1858 := by
  have h : (raw91seed1.coordZ bandW37Donor1858FastLabel (80 : Fin 91)).val = (band91W37OldWeight1858).val := by decide +kernel
  exact ZMod.val_injective 1009 h


set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W37VRows01858 : ∀ (i : Fin 35) (j : Fin 25),
    (BandW37Physical1858B ⟨0+i.val,by have := i.isLt;omega⟩ j : ZMod 1009) = band91W37V1858 ⟨0+i.val,by have := i.isLt;omega⟩ j := by
  have h : ∀ (i : Fin 35) (j : Fin 25), ((BandW37Physical1858B ⟨0+i.val,by have := i.isLt;omega⟩ j : ZMod 1009)).val = (band91W37V1858 ⟨0+i.val,by have := i.isLt;omega⟩ j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)


theorem band91W37VExact1858 (i : Fin 35) (j : Fin 25) :
    (BandW37Physical1858B i j : ZMod 1009) = band91W37V1858 i j := by
  let q : Fin 35 := ⟨i.val-0,by omega⟩
  have hq : (⟨0+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
    apply Fin.ext
    dsimp [q]
    omega
  rw [←hq]
  exact band91W37VRows01858 q j

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W37CLiterals1858 : ∀ (i : Fin 24) (j : Fin 25), BandW37Physical1858R i j = BandW37Norm1858B i j := by
  decide +kernel

theorem band91W37CPhysical1858 :
    band91ArmMatrix1818 bandW37Donor1858FastLabel * band91W37V1858 = BandW37Norm1858C := by
  ext i j
  have hA (k : Fin 35) : (BandW37Physical1858A i k : ZMod 1009) = band91ArmMatrix1818 bandW37Donor1858FastLabel i k :=
    bandW37Donor1858FastRead i k
  have hC : (BandW37Physical1858R i j : ZMod 1009) = BandW37Norm1858C i j :=
    congrArg (fun n : Nat => (n : ZMod 1009)) (band91W37CLiterals1858 i j)
  exact (Matrix.mul_apply (M:=band91ArmMatrix1818 bandW37Donor1858FastLabel) (N:=band91W37V1858) (i:=i) (k:=j)).trans
    ((by simpa only [hA,band91W37VExact1858] using BandW37Physical1858Exact i j :
      (∑ k : Fin 35, band91ArmMatrix1818 bandW37Donor1858FastLabel i k * band91W37V1858 k j) =
        (BandW37Physical1858R i j : ZMod 1009)).trans hC)

#print axioms band91W37Support1858
#print axioms band91W37WeightRead1858
#print axioms band91W37OldWeightRead1858
#print axioms band91W37VRows01858
#print axioms band91W37CPhysical1858
end RectangularH3.LowDeficit.BAND
