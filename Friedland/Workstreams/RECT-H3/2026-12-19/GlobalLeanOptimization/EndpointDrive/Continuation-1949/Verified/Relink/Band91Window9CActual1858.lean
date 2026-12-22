import Band91Window9VRows01858
import BandW9Donor1858FastRead
import BandW9Physical1858Fast1858
import BandW9Kernel1858Data

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


theorem band91W9VExact1858 (i : Fin 35) (j : Fin 26) :
    (BandW9Physical1858B i j : ZMod 1009) = band91W9V1858 i j := by
  let q : Fin 35 := ⟨i.val-0,by omega⟩
  have hq : (⟨0+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
    apply Fin.ext
    dsimp [q]
    omega
  rw [←hq]
  exact band91W9VRows01858 q j

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W9CLiterals1858 : ∀ (i : Fin 24) (j : Fin 26), BandW9Physical1858R i j = BandW9Norm1858B i j := by
  decide +kernel

theorem band91W9CPhysical1858 :
    band91ArmMatrix1818 bandW9Donor1858FastLabel * band91W9V1858 = BandW9Norm1858C := by
  ext i j
  have hA (k : Fin 35) : (BandW9Physical1858A i k : ZMod 1009) = band91ArmMatrix1818 bandW9Donor1858FastLabel i k :=
    bandW9Donor1858FastRead i k
  have hC : (BandW9Physical1858R i j : ZMod 1009) = BandW9Norm1858C i j :=
    congrArg (fun n : Nat => (n : ZMod 1009)) (band91W9CLiterals1858 i j)
  exact (Matrix.mul_apply (M:=band91ArmMatrix1818 bandW9Donor1858FastLabel) (N:=band91W9V1858) (i:=i) (k:=j)).trans
    ((by simpa only [hA,band91W9VExact1858] using BandW9Physical1858Exact i j :
      (∑ k : Fin 35, band91ArmMatrix1818 bandW9Donor1858FastLabel i k * band91W9V1858 k j) =
        (BandW9Physical1858R i j : ZMod 1009)).trans hC)

#print axioms band91W9CPhysical1858
end RectangularH3.LowDeficit.BAND
