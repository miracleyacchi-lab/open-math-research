import PaperJacobianIndependent82
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A designated square minor of realized derivative directions suffices. -/
namespace RectangularH3.Paper
open MvPolynomial Matrix
open scoped BigOperators Matrix
universe u
variable {K B J T : Type u} [Field K] [CharZero K] [Field B] [Algebra K B]
    [Fintype J] [DecidableEq J]

def actualJacobian82 (D : T → Derivation K B B) (f : J → B) :
    Matrix T J B := Matrix.of fun t j => D t (f j)

theorem independent_of_jacobian_minor82 (D : T → Derivation K B B) (f : J → B)
    (e : J ↪ T) (hd : ((actualJacobian82 D f).submatrix e id).det ≠ 0) :
    AlgebraicIndependent K f := by
  let M := (actualJacobian82 D f).submatrix e id
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hd)
  have hi : Function.Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hu
  apply independent_of_derivations82 D f
  intro u hz
  apply hi
  funext i
  rw [Matrix.mulVec_zero]
  change (∑ j, D (e i) (f j) * u j) = 0
  simpa only [mul_comm] using hz (e i)

#print axioms independent_of_jacobian_minor82
end RectangularH3.Paper
