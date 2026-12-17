import Mathlib.LinearAlgebra.Matrix.Rank

/-! Fix the pair marks and change only the actual coefficient matrix.
Every supported right-hand side is attained if the labelled vectors span. -/
namespace RectangularH3.Paper
open Matrix
open scoped Matrix
variable {K I P H : Type*} [Field K] [Fintype I]

theorem coefficient_motion_onto83 (F : Matrix I P K)
    (spanF : Submodule.span K (Set.range F.row) = ⊤) (Y : Matrix H P K) :
    ∃ D : Matrix H I K, D*F=Y := by
  classical
  have hsurj : Function.Surjective F.vecMul := by
    change Function.Surjective F.vecMulLinear
    apply LinearMap.range_eq_top.mp
    rwa [range_vecMulLinear]
  choose d hd using fun h : H => hsurj (Y.row h)
  refine ⟨Matrix.of d, ?_⟩
  apply Matrix.ext
  intro h p
  exact congrFun (hd h) p

#print axioms coefficient_motion_onto83
end RectangularH3.Paper
