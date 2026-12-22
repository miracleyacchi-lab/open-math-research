import Band91Arm1Read0To51818
import Band91Arm1Read6To111818
import Band91Arm1Read12To171818
import Band91Arm1Read18To231818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

theorem arm1_allPackedReads1818 (k : Fin 24) :
    pack betaArm1818 (List.ofFn (armRawNat1818 1 k)) = wordArm11818 k := by
  by_cases h6 : k.val < 6
  ·
    let u : Fin 6 := ⟨k.val-0, by omega⟩
    have hu : (⟨0+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
      apply Fin.ext
      dsimp [u]
      omega
    rw [← hu]
    exact arm1_read0to5_1818 u
  ·
    by_cases h12 : k.val < 12
    ·
      let u : Fin 6 := ⟨k.val-6, by omega⟩
      have hu : (⟨6+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
        apply Fin.ext
        dsimp [u]
        omega
      rw [← hu]
      exact arm1_read6to11_1818 u
    ·
      by_cases h18 : k.val < 18
      ·
        let u : Fin 6 := ⟨k.val-12, by omega⟩
        have hu : (⟨12+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
          apply Fin.ext
          dsimp [u]
          omega
        rw [← hu]
        exact arm1_read12to17_1818 u
      ·
        have hk24 := k.isLt
        let u : Fin 6 := ⟨k.val-18, by omega⟩
        have hu : (⟨18+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
          apply Fin.ext
          dsimp [u]
          omega
        rw [← hu]
        exact arm1_read18to23_1818 u


#print axioms arm1_allPackedReads1818
end RectangularH3.LowDeficit.BAND
