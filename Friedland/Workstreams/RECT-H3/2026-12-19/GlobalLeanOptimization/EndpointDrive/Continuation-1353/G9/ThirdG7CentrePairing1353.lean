import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RectangularH3.ThirdG9
open scoped BigOperators
variable {K X Y P Q : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [Fintype P] [Fintype Q]

/-- On the actual annihilators of earlier centres, adding either exact
centre lift does not change the residual bilinear equation. The two
lists contain the original preceding centres, not independent copies. -/
theorem actual_centre_pairing_transport (F : X →ₗ[K] Y →ₗ[K] K)
    (U : P → X) (V : Q → Y) (x : X) (y : Y)
    (u : P → K) (v : Q → K)
    (hxy : ∀ j, F x (V j) = 0) (hyx : ∀ i, F (U i) y = 0)
    (hprev : ∀ i j, F (U i) (V j) = 0) :
    F (x + ∑ i, u i • U i) (y + ∑ j, v j • V j) = F x y := by
  have hx : F x (∑ j, v j • V j) = 0 := by
    simp [map_sum, map_smul, hxy]
  have hu (i : P) : F (U i) (y + ∑ j, v j • V j) = 0 := by
    simp [map_add, map_sum, map_smul, hyx, hprev]
  have hh : F (∑ i, u i • U i) (y + ∑ j, v j • V j) = 0 := by
    simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hu]
  rw [map_add F x (∑ i, u i • U i), LinearMap.add_apply, hh, add_zero, map_add, hx, add_zero]

#print axioms actual_centre_pairing_transport
end RectangularH3.ThirdG9
