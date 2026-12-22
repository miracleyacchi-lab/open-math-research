import Band91Window1VRows01858
import Band91Window1VRows71858
import Band91Window1VRows141858
import Band91Window1VRows211858
import Band91Window1VRows281858
import BandW1Donor1858Physical
import BandW1Physical1858Exact1858
import BandW1Kernel1858Data

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


theorem band91W1VExact1858 (i : Fin 35) (j : Fin 31) :
    (BandW1Physical1858B i j : ZMod 1009) = band91W1V1858 i j := by
  by_cases h : i.val < 7
  · let q : Fin 7 := ⟨i.val-0,by omega⟩
    have hq : (⟨0+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
      apply Fin.ext
      dsimp [q]
      omega
    rw [← hq]
    exact band91W1VRows01858 q j
  · by_cases h : i.val < 14
    · let q : Fin 7 := ⟨i.val-7,by omega⟩
      have hq : (⟨7+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
        apply Fin.ext
        dsimp [q]
        omega
      rw [← hq]
      exact band91W1VRows71858 q j
    · by_cases h : i.val < 21
      · let q : Fin 7 := ⟨i.val-14,by omega⟩
        have hq : (⟨14+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
          apply Fin.ext
          dsimp [q]
          omega
        rw [← hq]
        exact band91W1VRows141858 q j
      · by_cases h : i.val < 28
        · let q : Fin 7 := ⟨i.val-21,by omega⟩
          have hq : (⟨21+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
            apply Fin.ext
            dsimp [q]
            omega
          rw [← hq]
          exact band91W1VRows211858 q j
        · let q : Fin 7 := ⟨i.val-28,by omega⟩
          have hq : (⟨28+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
            apply Fin.ext
            dsimp [q]
            omega
          rw [← hq]
          exact band91W1VRows281858 q j

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W1CLiterals1858 : ∀ (i : Fin 24) (j : Fin 31),
    BandW1Physical1858R i j = BandW1Norm1858B i j := by
  decide +kernel

theorem band91W1CPhysical1858 :
    band91ArmMatrix1818 bandW1Donor1858Label * band91W1V1858 = BandW1Norm1858C := by
  ext i j
  have hA (k : Fin 35) : (BandW1Physical1858A i k : ZMod 1009) =
      band91ArmMatrix1818 bandW1Donor1858Label i k := bandW1Donor1858Physical i k
  have hC : (BandW1Physical1858R i j : ZMod 1009) = BandW1Norm1858C i j :=
    congrArg (fun n : Nat => (n : ZMod 1009)) (band91W1CLiterals1858 i j)
  exact (Matrix.mul_apply (M:=band91ArmMatrix1818 bandW1Donor1858Label)
    (N:=band91W1V1858) (i:=i) (k:=j)).trans
    ((by simpa only [hA,band91W1VExact1858] using BandW1Physical1858Exact i j :
      (∑ k : Fin 35, band91ArmMatrix1818 bandW1Donor1858Label i k * band91W1V1858 k j) =
        (BandW1Physical1858R i j : ZMod 1009)).trans hC)

#print axioms band91W1VExact1858
#print axioms band91W1CPhysical1858
end RectangularH3.LowDeficit.BAND
