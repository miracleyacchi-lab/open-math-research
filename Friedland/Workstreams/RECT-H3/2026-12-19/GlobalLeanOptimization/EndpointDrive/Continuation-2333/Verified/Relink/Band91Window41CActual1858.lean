import Band91Window41OldReader1858
import BandW41Donor1858FastRead
import Band91ContiguousSupport1858
import Band91SingleOldStep1858
import Band91Arm90NativeKernel1818
import BandW41Physical1858Fast1858
import BandW41Kernel1858Data

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W41Slot1858 : Fin 6 ⊕ (Fin 1 × Fin 11) ≃ Fin 17 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
def band91W41Fresh1858 (_a : Fin 1) : Matrix (Fin 35) (Fin 11) (ZMod 1009) := nArm901818
def band91W41Weight1858 (_a : Fin 1) : ZMod 1009 := 875
def band91W41OldWeight1858 : ZMod 1009 := 908
def band91W41V1858 : Matrix (Fin 35) (Fin 17) (ZMod 1009) := fun i j =>
  band91V1858 band91W41OldReader1858 band91W41Fresh1858 band91W41OldWeight1858 band91W41Weight1858 i (band91W41Slot1858.symm j)
abbrev band91W41Pick1858 := band91FreshLabel1858 90 1 (by decide)
theorem band91W41Support1858 : ∀ k : Fin 91, k ≠ 89 → (k.val < 90 ∨ 91 ≤ k.val) →
    raw91seed1.coordZ bandW41Donor1858FastLabel k = 0 := by
  have h : ∀ k : Fin 91, k ≠ 89 → (k.val < 90 ∨ 91 ≤ k.val) →
      (raw91seed1.coordZ bandW41Donor1858FastLabel k).val = 0 := by decide +kernel
  intro k hne ho
  exact ZMod.val_injective 1009 (h k hne ho)
theorem band91W41WeightRead1858 : ∀ a : Fin 1,
    raw91seed1.coordZ bandW41Donor1858FastLabel (band91W41Pick1858 a) = band91W41Weight1858 a := by
  have h : ∀ a : Fin 1,
      (raw91seed1.coordZ bandW41Donor1858FastLabel (band91W41Pick1858 a)).val = (band91W41Weight1858 a).val := by decide +kernel
  intro a
  exact ZMod.val_injective 1009 (h a)
theorem band91W41OldWeightRead1858 : raw91seed1.coordZ bandW41Donor1858FastLabel (89 : Fin 91) = band91W41OldWeight1858 := by
  have h : (raw91seed1.coordZ bandW41Donor1858FastLabel (89 : Fin 91)).val = (band91W41OldWeight1858).val := by decide +kernel
  exact ZMod.val_injective 1009 h


set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W41VRows01858 : ∀ (i : Fin 35) (j : Fin 17),
    (BandW41Physical1858B ⟨0+i.val,by have := i.isLt;omega⟩ j : ZMod 1009) = band91W41V1858 ⟨0+i.val,by have := i.isLt;omega⟩ j := by
  have h : ∀ (i : Fin 35) (j : Fin 17), ((BandW41Physical1858B ⟨0+i.val,by have := i.isLt;omega⟩ j : ZMod 1009)).val = (band91W41V1858 ⟨0+i.val,by have := i.isLt;omega⟩ j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)


theorem band91W41VExact1858 (i : Fin 35) (j : Fin 17) :
    (BandW41Physical1858B i j : ZMod 1009) = band91W41V1858 i j := by
  let q : Fin 35 := ⟨i.val-0,by omega⟩
  have hq : (⟨0+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
    apply Fin.ext
    dsimp [q]
    omega
  rw [←hq]
  exact band91W41VRows01858 q j

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W41CLiterals1858 : ∀ (i : Fin 24) (j : Fin 17), BandW41Physical1858R i j = BandW41Norm1858B i j := by
  decide +kernel

theorem band91W41CPhysical1858 :
    band91ArmMatrix1818 bandW41Donor1858FastLabel * band91W41V1858 = BandW41Norm1858C := by
  ext i j
  have hA (k : Fin 35) : (BandW41Physical1858A i k : ZMod 1009) = band91ArmMatrix1818 bandW41Donor1858FastLabel i k :=
    bandW41Donor1858FastRead i k
  have hC : (BandW41Physical1858R i j : ZMod 1009) = BandW41Norm1858C i j :=
    congrArg (fun n : Nat => (n : ZMod 1009)) (band91W41CLiterals1858 i j)
  exact (Matrix.mul_apply (M:=band91ArmMatrix1818 bandW41Donor1858FastLabel) (N:=band91W41V1858) (i:=i) (k:=j)).trans
    ((by simpa only [hA,band91W41VExact1858] using BandW41Physical1858Exact i j :
      (∑ k : Fin 35, band91ArmMatrix1818 bandW41Donor1858FastLabel i k * band91W41V1858 k j) =
        (BandW41Physical1858R i j : ZMod 1009)).trans hC)

#print axioms band91W41Support1858
#print axioms band91W41WeightRead1858
#print axioms band91W41OldWeightRead1858
#print axioms band91W41VRows01858
#print axioms band91W41CPhysical1858
end RectangularH3.LowDeficit.BAND
