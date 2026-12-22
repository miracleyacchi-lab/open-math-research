import Band91Arm0Read1to61818
import Band91Arm0Read7to121818
import Band91Arm0Read13to181818
import Band91Arm0Read19to231818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

theorem arm0_allPackedReads1818 (k : Fin 24) :
    pack betaArm1818 (List.ofFn (armRawNat1818 0 k)) = wordArm01818 k := by
  by_cases h0 : k.val = 0
  · have hk : k = 0 := Fin.ext h0
    rw [hk]
    exact arm0_firstPackedRead1818
  · by_cases h1 : k.val < 7
    · let u : Fin 6 := ⟨k.val-1, by omega⟩
      have hu : (⟨1+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
        apply Fin.ext
        dsimp [u]
        omega
      rw [← hu]
      exact arm0_read1to6_1818 u
    · by_cases h7 : k.val < 13
      · let u : Fin 6 := ⟨k.val-7, by omega⟩
        have hu : (⟨7+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
          apply Fin.ext
          dsimp [u]
          omega
        rw [← hu]
        exact arm0_read7to12_1818 u
      · by_cases h13 : k.val < 19
        · let u : Fin 6 := ⟨k.val-13, by omega⟩
          have hu : (⟨13+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
            apply Fin.ext
            dsimp [u]
            omega
          rw [← hu]
          exact arm0_read13to18_1818 u
        · have h24 := k.isLt
          let u : Fin 5 := ⟨k.val-19, by omega⟩
          have hu : (⟨19+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
            apply Fin.ext
            dsimp [u]
            omega
          rw [← hu]
          exact arm0_read19to23_1818 u

theorem normalized_arm0_row0_exact1818 (v : Fin 35) :
    (∑ k : Fin 24, (uArm01818 0 k : ZMod 1009) * armPhysical1818 0 k v) =
      (rArm01818 0 v : ZMod 1009) :=
  normalized_arm0_row0_of_readback1818 arm0_allPackedReads1818 v

#print axioms arm0_allPackedReads1818
#print axioms normalized_arm0_row0_exact1818
end RectangularH3.LowDeficit.BAND
