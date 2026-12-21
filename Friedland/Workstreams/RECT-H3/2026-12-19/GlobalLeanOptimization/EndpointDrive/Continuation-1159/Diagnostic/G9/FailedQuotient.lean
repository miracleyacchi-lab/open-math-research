import ThirdG9G2RightRadical1159
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

namespace RectangularH3.ThirdG9
open Module
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

noncomputable def g2_right_radical_quot_equiv
    (F : X →ₗ[K] Y →ₗ[K] K) (x₂ : X) (g : Y) (hg : F x₂ g ≠ 0) :
    ((Y × Y) ⧸ LinearMap.ker (g2RightRadicalConstraints F x₂)) ≃ₗ[K]
      LinearMap.range F.flip × K :=
  LinearMap.quotKerEquivOfSurjective (g2RightRadicalConstraints F x₂)
    (g2_right_radical_constraints_surj F x₂ g hg)

theorem g2_right_radical_quot_finrank_eq_image
    (F : X →ₗ[K] Y →ₗ[K] K) (x₂ : X) (g : Y) (hg : F x₂ g ≠ 0) :
    finrank K ((Y × Y) ⧸ LinearMap.ker (g2RightRadicalConstraints F x₂)) =
      finrank K (LinearMap.range F.flip × K) :=
  (g2_right_radical_quot_equiv F x₂ g hg).finrank_eq

theorem g2_right_radical_product_finrank
    (F : X →ₗ[K] Y →ₗ[K] K) [Module.Finite K (LinearMap.range F.flip)] :
    finrank K (LinearMap.range F.flip × K) = finrank K (LinearMap.range F.flip) + 1 := by
  rw [Module.finrank_prod, Module.finrank_self]

theorem g2_right_radical_exact_codim
    (F : X →ₗ[K] Y →ₗ[K] K) [Module.Finite K (LinearMap.range F.flip)]
    (x₂ : X) (g : Y) (hg : F x₂ g ≠ 0) :
    finrank K ((Y × Y) ⧸ LinearMap.ker (g2RightRadicalConstraints F x₂)) =
      finrank K (LinearMap.range F.flip) + 1 :=
  (g2_right_radical_quot_finrank_eq_image F x₂ g hg).trans
    (g2_right_radical_product_finrank F)

#print axioms g2_right_radical_quot_equiv
#print axioms g2_right_radical_quot_finrank_eq_image
#print axioms g2_right_radical_exact_codim
end RectangularH3.ThirdG9
