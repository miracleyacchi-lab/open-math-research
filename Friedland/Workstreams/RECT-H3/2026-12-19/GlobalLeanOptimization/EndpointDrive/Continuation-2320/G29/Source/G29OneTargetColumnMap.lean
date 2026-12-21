import G29OneTargetInjectiveChart

namespace RectangularH3.G29OneTarget
open Matrix
open scoped BigOperators

/-- The actual action of a donor on a coefficient vector. -/
def columnMap {I B : Type*} [Fintype I] [AddCommGroup B] [Module ℂ B]
    (Y : I → B) : (I → ℂ) →ₗ[ℂ] B where
  toFun u := ∑ i, u i • Y i
  map_add' u v := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a u := by simp [Pi.smul_apply, smul_smul, Finset.smul_sum]

theorem columnMap_eq_mulVec {I B : Type*} [Fintype I]
    [AddCommGroup B] [Module ℂ B] {k : Nat}
    (P : B →ₗ[ℂ] (Fin k → ℂ)) (Y : I → B) (u : I → ℂ) :
    P (columnMap Y u) = (Matrix.of fun l i => P (Y i) l).mulVec u := by
  funext l
  simp [columnMap, Matrix.mulVec, dotProduct, mul_comm]

#print axioms columnMap_eq_mulVec
end RectangularH3.G29OneTarget
