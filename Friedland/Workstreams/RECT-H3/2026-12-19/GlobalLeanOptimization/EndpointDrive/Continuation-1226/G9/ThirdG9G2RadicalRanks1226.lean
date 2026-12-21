import ThirdG9G2LeftRadical1159
import ThirdG9G2BothRadical1159
import ThirdG9G2RightRadicalRank1159

namespace RectangularH3.ThirdG9
open Module
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

theorem g2_left_radical_range_eq_top
    (F : X →ₗ[K] Y →ₗ[K] K) (y : Y) (e : X) (he : F e y ≠ 0) :
    LinearMap.range (g2LeftRadicalConstraints F y) = ⊤ :=
  LinearMap.range_eq_top.mpr (g2_left_radical_constraints_surj F y e he)

theorem g2_left_radical_range_finrank
    (F : X →ₗ[K] Y →ₗ[K] K) [Module.Finite K (LinearMap.range F)]
    [Module.Free K (LinearMap.range F)]
    (y : Y) (e : X) (he : F e y ≠ 0) :
    finrank K (LinearMap.range (g2LeftRadicalConstraints F y)) =
      finrank K (LinearMap.range F) + 2 := by
  rw [g2_left_radical_range_eq_top F y e he, finrank_top,
    Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  omega

theorem g2_both_radical_range_eq_top (F : X →ₗ[K] Y →ₗ[K] K) :
    LinearMap.range (g2BothRadicalConstraints F) = ⊤ :=
  LinearMap.range_eq_top.mpr (g2_both_radical_constraints_surj F)

theorem g2_both_radical_range_finrank
    (F : X →ₗ[K] Y →ₗ[K] K) [Module.Finite K (LinearMap.range F)]
    [Module.Free K (LinearMap.range F)] [Module.Finite K (LinearMap.range F.flip)]
    [Module.Free K (LinearMap.range F.flip)] [Module.Finite K Y] :
    finrank K (LinearMap.range (g2BothRadicalConstraints F)) =
      2 * finrank K (LinearMap.range F) := by
  rw [g2_both_radical_range_eq_top F, finrank_top,
    Module.finrank_prod, g2_right_radical_flip_range_finrank_eq F]
  omega

theorem g2_original_roster_left (F : X →ₗ[K] Y →ₗ[K] K)
    (xβ xk v : X) (yβ yk : Y) :
    g2LeftRadicalConstraints F yβ ((xβ,v), xk) = 0 ↔
      F xk = 0 ∧ F xβ yβ = 0 ∧ F xk yk = 0 ∧ F v yβ = 0 ∧ F xk yβ = 0 := by
  rw [g2_left_radical_constraints_kernel_iff F xβ v xk yβ yk]
  simp [g2FourRows, Prod.ext_iff]

theorem g2_original_roster_right (F : X →ₗ[K] Y →ₗ[K] K)
    (xβ xk v : X) (yβ yk : Y) :
    g2RightRadicalConstraints F xk (yβ, yk) = 0 ↔
      F.flip yβ = 0 ∧ F xβ yβ = 0 ∧ F xk yk = 0 ∧ F v yβ = 0 ∧ F xk yβ = 0 := by
  rw [g2_right_radical_constraints_kernel_iff F xβ v xk yβ yk]
  simp [g2FourRows, Prod.ext_iff]

#print axioms g2_left_radical_range_finrank
#print axioms g2_both_radical_range_finrank
#print axioms g2_original_roster_left
#print axioms g2_original_roster_right
end RectangularH3.ThirdG9
