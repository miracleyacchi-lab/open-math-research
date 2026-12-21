import ThirdG9G2RightRadical1159
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RectangularH3.ThirdG9
open Module
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

theorem g2_right_radical_range_eq_top
    (F : X →ₗ[K] Y →ₗ[K] K) (x₂ : X) (g : Y) (hg : F x₂ g ≠ 0) :
    LinearMap.range (g2RightRadicalConstraints F x₂) = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  exact g2_right_radical_constraints_surj F x₂ g hg

theorem g2_right_radical_flip_range_finrank_eq
    [Module.Finite K Y] (F : X →ₗ[K] Y →ₗ[K] K) :
    finrank K (LinearMap.range F.flip) = finrank K (LinearMap.range F) := by
  rw [← LinearMap.dualAnnihilator_ker_eq_range_flip,
    ← LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.finrank_range_dualMap_eq_finrank_range]

section
variable {P V : Type*} [AddCommGroup P] [Module K P] [AddCommGroup V] [Module K V]
variable [Module.Finite K V] [Module.Free K V]

private theorem finrank_range_top_prod (L : P →ₗ[K] V × K)
    (ht : LinearMap.range L = ⊤) :
    finrank K (LinearMap.range L) = finrank K V + 1 := by
  rw [ht, finrank_top, Module.finrank_prod, Module.finrank_self]
end

theorem g2_right_radical_range_finrank
    (F : X →ₗ[K] Y →ₗ[K] K) [Module.Finite K (LinearMap.range F.flip)]
    [Module.Free K (LinearMap.range F.flip)]
    (x₂ : X) (g : Y) (hg : F x₂ g ≠ 0) :
    finrank K (LinearMap.range (g2RightRadicalConstraints F x₂)) =
      finrank K (LinearMap.range F.flip) + 1 := by
  apply finrank_range_top_prod
  exact g2_right_radical_range_eq_top F x₂ g hg

#print axioms g2_right_radical_range_eq_top
#print axioms g2_right_radical_flip_range_finrank_eq
#print axioms g2_right_radical_range_finrank
end RectangularH3.ThirdG9
