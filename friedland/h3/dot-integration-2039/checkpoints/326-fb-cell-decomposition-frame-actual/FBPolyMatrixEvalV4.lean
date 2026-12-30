import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Eval.Defs

/- Exact polynomial chart to actual annihilator basis.  It uses the
   genuine frame on physical radial columns, a nonzero complement
   determinant, and the literal normalized adjugate. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K : Type*} [Field K]

section Eval
variable {I N H : Type*}

theorem eval_matrix_mul [Fintype N] (t:K)
    (A:Matrix I N (Polynomial K)) (B:Matrix N H (Polynomial K)) :
    (A*B).map (Polynomial.evalRingHom t) =
      A.map (Polynomial.evalRingHom t)*B.map (Polynomial.evalRingHom t) := by
  ext i j
  change (Polynomial.evalRingHom t) (∑ n:N,A i n*B n j)=
    ∑ n:N,(Polynomial.evalRingHom t) (A i n)*(Polynomial.evalRingHom t) (B n j)
  rw [map_sum]
  simp only [map_mul]

theorem eval_matrix_smul (t:K) (d:Polynomial K) (A:Matrix I H (Polynomial K)) :
    (d•A).map (Polynomial.evalRingHom t)=d.eval t•A.map (Polynomial.evalRingHom t) := by
  ext i j
  change (Polynomial.evalRingHom t) (d*A i j)=d.eval t*(Polynomial.evalRingHom t) (A i j)
  exact map_mul (Polynomial.evalRingHom t) d (A i j)

theorem eval_matrix_one [DecidableEq N] (t:K) :
    (1:Matrix N N (Polynomial K)).map (Polynomial.evalRingHom t)=1 := by
  ext i j
  by_cases h:i=j <;> simp [Matrix.one_apply,h]
end Eval

#print axioms eval_matrix_mul
#print axioms eval_matrix_smul
#print axioms eval_matrix_one
end RectangularH3.FBOriginalV24
