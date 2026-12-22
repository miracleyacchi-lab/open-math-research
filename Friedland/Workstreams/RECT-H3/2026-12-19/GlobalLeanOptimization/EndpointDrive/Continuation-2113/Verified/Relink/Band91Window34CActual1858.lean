import Band91Window34VRows01858
import Band91Window34VRows121858
import Band91Window34VRows241858
import BandW34Donor1858FastRead
import BandW34Physical1858Fast1858
import BandW34Kernel1858Data

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


theorem band91W34VExact1858 (i : Fin 35) (j : Fin 31) :
    (BandW34Physical1858B i j : ZMod 1009) = band91W34V1858 i j := by
  by_cases h : i.val < 12
  · let q : Fin 12 := ⟨i.val-0,by omega⟩
    have hq : (⟨0+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
      apply Fin.ext
      dsimp [q]
      omega
    rw [←hq]
    exact band91W34VRows01858 q j
  · by_cases h : i.val < 24
    · let q : Fin 12 := ⟨i.val-12,by omega⟩
      have hq : (⟨12+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
        apply Fin.ext
        dsimp [q]
        omega
      rw [←hq]
      exact band91W34VRows121858 q j
    · let q : Fin 11 := ⟨i.val-24,by omega⟩
      have hq : (⟨24+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
        apply Fin.ext
        dsimp [q]
        omega
      rw [←hq]
      exact band91W34VRows241858 q j

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W34CLiterals1858 : ∀ (i : Fin 24) (j : Fin 31), BandW34Physical1858R i j = BandW34Norm1858B i j := by
  decide +kernel

theorem band91W34CPhysical1858 :
    band91ArmMatrix1818 bandW34Donor1858FastLabel * band91W34V1858 = BandW34Norm1858C := by
  ext i j
  have hA (k : Fin 35) : (BandW34Physical1858A i k : ZMod 1009) = band91ArmMatrix1818 bandW34Donor1858FastLabel i k :=
    bandW34Donor1858FastRead i k
  have hC : (BandW34Physical1858R i j : ZMod 1009) = BandW34Norm1858C i j :=
    congrArg (fun n : Nat => (n : ZMod 1009)) (band91W34CLiterals1858 i j)
  exact (Matrix.mul_apply (M:=band91ArmMatrix1818 bandW34Donor1858FastLabel) (N:=band91W34V1858) (i:=i) (k:=j)).trans
    ((by simpa only [hA,band91W34VExact1858] using BandW34Physical1858Exact i j :
      (∑ k : Fin 35, band91ArmMatrix1818 bandW34Donor1858FastLabel i k * band91W34V1858 k j) =
        (BandW34Physical1858R i j : ZMod 1009)).trans hC)

#print axioms band91W34CPhysical1858
end RectangularH3.LowDeficit.BAND
