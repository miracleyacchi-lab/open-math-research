import Band91Window16VRows01858
import BandW16Donor1858FastRead
import BandW16Physical1858Fast1858
import BandW16Kernel1858Data

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


theorem band91W16VExact1858 (i : Fin 35) (j : Fin 34) :
    (BandW16Physical1858B i j : ZMod 1009) = band91W16V1858 i j := by
  let q : Fin 35 := ⟨i.val-0,by omega⟩
  have hq : (⟨0+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
    apply Fin.ext
    dsimp [q]
    omega
  rw [←hq]
  exact band91W16VRows01858 q j

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W16CLiterals1858 : ∀ (i : Fin 24) (j : Fin 34), BandW16Physical1858R i j = BandW16Norm1858B i j := by
  decide +kernel

theorem band91W16CPhysical1858 :
    band91ArmMatrix1818 bandW16Donor1858FastLabel * band91W16V1858 = BandW16Norm1858C := by
  ext i j
  have hA (k : Fin 35) : (BandW16Physical1858A i k : ZMod 1009) = band91ArmMatrix1818 bandW16Donor1858FastLabel i k :=
    bandW16Donor1858FastRead i k
  have hC : (BandW16Physical1858R i j : ZMod 1009) = BandW16Norm1858C i j :=
    congrArg (fun n : Nat => (n : ZMod 1009)) (band91W16CLiterals1858 i j)
  exact (Matrix.mul_apply (M:=band91ArmMatrix1818 bandW16Donor1858FastLabel) (N:=band91W16V1858) (i:=i) (k:=j)).trans
    ((by simpa only [hA,band91W16VExact1858] using BandW16Physical1858Exact i j :
      (∑ k : Fin 35, band91ArmMatrix1818 bandW16Donor1858FastLabel i k * band91W16V1858 k j) =
        (BandW16Physical1858R i j : ZMod 1009)).trans hC)

#print axioms band91W16CPhysical1858
end RectangularH3.LowDeficit.BAND
