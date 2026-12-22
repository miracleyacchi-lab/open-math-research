import Band91Arm0NormWords1To81818
import Band91Arm0NormWords9To161818
import Band91Arm0NormWords17To231818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

theorem arm0_allPackedRelations1818 : ∀ i : Fin 24,
    (∑ k : Fin 24, uAllArm01818 i k * wordArm01818 k) =
      pack betaArm1818 (List.ofFn (rAllArm01818 i)) +
      1009 * pack betaArm1818 (List.ofFn (qAllArm01818 i)) := by
  intro k
  by_cases h0 : k.val = 0
  · have hk : k = 0 := Fin.ext h0
    rw [hk]
    have hu : ∀ k : Fin 24, uAllArm01818 0 k = uArm01818 0 k := by decide +kernel
    have hr : ∀ v : Fin 35, rAllArm01818 0 v = rArm01818 0 v := by decide +kernel
    have hq : ∀ v : Fin 35, qAllArm01818 0 v = qArm01818 0 v := by decide +kernel
    have hre : rAllArm01818 0 = rArm01818 0 := funext hr
    have hqe : qAllArm01818 0 = qArm01818 0 := funext hq
    simpa only [hu,hre,hqe] using arm0_firstPackedRelation1818 0
  · by_cases h1 : k.val < 9
    · let u : Fin 8 := ⟨k.val-1, by omega⟩
      have hu : (⟨1+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
        apply Fin.ext
        dsimp [u]
        omega
      rw [← hu]
      exact arm0_normWords1To8_1818 u
    · by_cases h9 : k.val < 17
      · let u : Fin 8 := ⟨k.val-9, by omega⟩
        have hu : (⟨9+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
          apply Fin.ext
          dsimp [u]
          omega
        rw [← hu]
        exact arm0_normWords9To16_1818 u
      · have h24 := k.isLt
        let u : Fin 7 := ⟨k.val-17, by omega⟩
        have hu : (⟨17+u.val, by have := u.isLt; omega⟩ : Fin 24) = k := by
          apply Fin.ext
          dsimp [u]
          omega
        rw [← hu]
        exact arm0_normWords17To23_1818 u

theorem normalized_arm0_exact1818 (i : Fin 24) (v : Fin 35) :
    (∑ k : Fin 24, (uAllArm01818 i k : ZMod 1009) * armPhysical1818 0 k v) =
      (rAllArm01818 i v : ZMod 1009) := by
  have e := zmod_matmul_of_exact_packed_rows1312 (B:=betaArm1818) (p:=1009) (by decide)
      uAllArm01818 (armRawNat1818 0) rAllArm01818 qAllArm01818 wordArm01818 arm0_allPackedReads1818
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
        have hq : qAllArm01818 i j < 32768 := Nat.mod_lt _ (by decide)
        have hr : rAllArm01818 i j < 1009 := Nat.mod_lt _ (by decide)
        change _ < 33554432
        omega)
      arm0_allPackedRelations1818 i v
  simpa only [armRawNat_cast1818] using e


#print axioms arm0_allPackedRelations1818
#print axioms normalized_arm0_exact1818
end RectangularH3.LowDeficit.BAND
