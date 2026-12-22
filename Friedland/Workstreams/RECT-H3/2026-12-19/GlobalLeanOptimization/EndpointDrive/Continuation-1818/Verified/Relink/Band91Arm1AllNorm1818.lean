import Band91Arm1AllReads1818
import Band91Arm1NormWords0To71818
import Band91Arm1NormWords8To151818
import Band91Arm1NormWords16To231818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

theorem arm1_allPackedRelations1818 (k : Fin 24) :
    (∑ j : Fin 24, uAllArm11818 k j * wordArm11818 j) = pack betaArm1818 (List.ofFn (rAllArm11818 k)) + 1009 * pack betaArm1818 (List.ofFn (qAllArm11818 k)) := by
  by_cases h8 : k.val < 8
  ·
    let u : Fin 8 := ⟨k.val-0, by omega⟩
    have hu : (⟨0+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
      apply Fin.ext
      dsimp [u]
      omega
    rw [← hu]
    exact arm1_normWords0To7_1818 u
  ·
    by_cases h16 : k.val < 16
    ·
      let u : Fin 8 := ⟨k.val-8, by omega⟩
      have hu : (⟨8+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
        apply Fin.ext
        dsimp [u]
        omega
      rw [← hu]
      exact arm1_normWords8To15_1818 u
    ·
      have hk24 := k.isLt
      let u : Fin 8 := ⟨k.val-16, by omega⟩
      have hu : (⟨16+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
        apply Fin.ext
        dsimp [u]
        omega
      rw [← hu]
      exact arm1_normWords16To23_1818 u

theorem normalized_arm1_exact1818 (i : Fin 24) (v : Fin 35) :
    (∑ k : Fin 24, (uAllArm11818 i k : ZMod 1009) * armPhysical1818 1 k v) =
      (rAllArm11818 i v : ZMod 1009) := by
  have e := zmod_matmul_of_exact_packed_rows1312 (B:=betaArm1818) (p:=1009) (by decide)
      uAllArm11818 (armRawNat1818 1) rAllArm11818 qAllArm11818 wordArm11818 arm1_allPackedReads1818
      (by
        intro i j
        calc
          _ ≤ ∑ _k : Fin 24, 1008 * 1008 := by
            apply Finset.sum_le_sum
            intro k _
            exact Nat.mul_le_mul
              (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
              (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
          _ < betaArm1818 := by decide +kernel)
      (fun i j => Nat.mod_lt _ (by decide))
      (by
        intro i j
        have hq : qAllArm11818 i j < 32768 := Nat.mod_lt _ (by decide)
        have hr : rAllArm11818 i j < 1009 := Nat.mod_lt _ (by decide)
        change _ < 33554432
        omega)
      arm1_allPackedRelations1818 i v
  simpa only [armRawNat_cast1818] using e




#print axioms arm1_allPackedRelations1818
#print axioms normalized_arm1_exact1818
end RectangularH3.LowDeficit.BAND
