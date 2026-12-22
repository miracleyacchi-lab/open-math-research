import Band91InitialArmPacked1818

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix

def band91ArmMatrix1818 (t : Fin 134) : Matrix (Fin 24) (Fin 35) (ZMod 1009) :=
  armPhysical1818 t

/-- If the actual tensor's k-th slice has been reconstructed in the common
pair-kernel frame, then its coefficients satisfy the exact original two
arms. No independent numerical frame is used here. -/
theorem band91_actual_slice_arms1818
    (u : TensorIndex 13 13 91 → ZMod 1009)
    (h : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ)ᵀ).mulVec u = 0)
    (k : Fin 91) (z : Fin 35 → ZMod 1009)
    (hread : ∀ i j, u (i,j,k) = ∑ v : Fin 35, (pairNat1818 i j v : ZMod 1009) * z v) :
    (band91ArmMatrix1818 (Fin.castLE (by decide : 91 ≤ 134) k)).mulVec z = 0 := by
  obtain ⟨hx,hy⟩ := literal_initial91seed1_zero1741 u h k
  funext r
  let t : Fin 134 := Fin.castLE (by decide : 91 ≤ 134) k
  change (∑ v : Fin 35, armPhysical1818 t r v * z v) = 0
  by_cases hr : r.val < 12
  · let i : Fin 13 := ⟨r.val+1,by omega⟩
    have he (v : Fin 35) : armPhysical1818 t r v =
        ∑ j : Fin 13, raw91seed1.coordY t j * (pairNat1818 i j v : ZMod 1009) := by
      simp only [armPhysical1818,hr,dite_true,i]
    calc
      _ = ∑ v : Fin 35, ∑ j : Fin 13, (raw91seed1.coordY t j *
          (pairNat1818 i j v : ZMod 1009)) * z v := by
        simp only [he,Finset.sum_mul]
      _ = ∑ j : Fin 13, raw91seed1.coordY t j * u (i,j,k) := by
        rw [Finset.sum_comm]
        simp_rw [mul_assoc,← Finset.mul_sum,← hread i]
      _ = 0 := hx i
  · let j : Fin 13 := ⟨r.val-11,by have := r.isLt; omega⟩
    have he (v : Fin 35) : armPhysical1818 t r v =
        ∑ i : Fin 13, raw91seed1.coordX t i * (pairNat1818 i j v : ZMod 1009) := by
      simp only [armPhysical1818,hr,dite_false,j]
    calc
      _ = ∑ v : Fin 35, ∑ i : Fin 13, (raw91seed1.coordX t i *
          (pairNat1818 i j v : ZMod 1009)) * z v := by
        simp only [he,Finset.sum_mul]
      _ = ∑ i : Fin 13, raw91seed1.coordX t i * u (i,j,k) := by
        rw [Finset.sum_comm]
        simp_rw [mul_assoc,← Finset.mul_sum,← hread]
      _ = 0 := hy j

#print axioms band91_actual_slice_arms1818
end RectangularH3.LowDeficit.BAND
