import Band91Window0DonorRead1To61818
import Band91Window0DonorRead7To121818
import Band91Window0DonorRead13To181818
import Band91Window0DonorRead19To231818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

theorem donor91_allCachedWords1818 (k : Fin 24) :
    pack betaArm1818 (List.ofFn (donor91ArmCached1818 k)) = donor91ArmWord1818 k := by
  by_cases h0 : k.val = 0
  · have hk : k = 0 := Fin.ext h0
    rw [hk]
    exact donor91ArmWord0_cached1818
  · by_cases h1 : k.val < 7
    · let u : Fin 6 := ⟨k.val-1, by omega⟩
      have hu : (⟨1+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
        apply Fin.ext
        dsimp [u]
        omega
      rw [← hu]
      exact donor91_read_1_6_1818 u
    · by_cases h7 : k.val < 13
      · let u : Fin 6 := ⟨k.val-7, by omega⟩
        have hu : (⟨7+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
          apply Fin.ext
          dsimp [u]
          omega
        rw [← hu]
        exact donor91_read_7_12_1818 u
      · by_cases h13 : k.val < 19
        · let u : Fin 6 := ⟨k.val-13, by omega⟩
          have hu : (⟨13+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
            apply Fin.ext
            dsimp [u]
            omega
          rw [← hu]
          exact donor91_read_13_18_1818 u
        · have h24 := k.isLt
          let u : Fin 5 := ⟨k.val-19, by omega⟩
          have hu : (⟨19+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
            apply Fin.ext
            dsimp [u]
            omega
          rw [← hu]
          exact donor91_read_19_23_1818 u

theorem donor91_allPhysicalWords1818 (k : Fin 24) :
    pack betaArm1818 (List.ofFn (armRawNat1818 donor91win0 k)) = donor91ArmWord1818 k :=
  (congrArg (fun f : Fin 35 → Nat => pack betaArm1818 (List.ofFn f))
    (funext (donor91ArmCached_eq1818 k))).trans (donor91_allCachedWords1818 k)

#print axioms donor91_allCachedWords1818
#print axioms donor91_allPhysicalWords1818
end RectangularH3.LowDeficit.BAND
