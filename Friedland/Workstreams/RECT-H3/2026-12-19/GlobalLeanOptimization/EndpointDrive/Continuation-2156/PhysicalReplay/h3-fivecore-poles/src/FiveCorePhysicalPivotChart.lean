import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Matrix.Block

namespace RectangularH3.FiveCorePoles
open Matrix

variable {K I J : Type*} [CommRing K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- With the literal radial rows split into pivot and free columns,
these columns are the unnormalized coordinate vectors of the quotient.
They are polynomial in the original product variables. -/
def physicalPivotCols (B : Matrix I I K) (C : Matrix I J K) :
    Matrix (I ⊕ J) J K :=
  Matrix.of fun i j => Sum.elim (fun t => (-(B.adjugate * C)) t j)
    (fun t => (B.det • (1 : Matrix J J K)) t j) i

theorem physicalPivotCols_annihilate (B : Matrix I I K) (C : Matrix I J K) :
    (Matrix.of (fun i j => Sum.elim (fun t => B i t) (fun t => C i t) j)) * physicalPivotCols B C = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, physicalPivotCols,
    Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, Matrix.of_apply]
  change (B * (-(B.adjugate * C))) i j + (C * (B.det • (1 : Matrix J J K))) i j = 0
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.neg_apply, neg_add_cancel]

/-- Read back the original certificate slope without recalculating its
inverse: any checked kernel with the free scalar d is the same physical
quotient chart after scaling, provided the pivot determinant is a unit. -/
theorem physicalPivotCols_readback (B : Matrix I I K) (C U : Matrix I J K) (d : K)
    (h : B * U + C * (d • (1 : Matrix J J K)) = 0) :
    (B.det • (Matrix.of fun i j => Sum.elim (fun t => U t j)
      (fun t => (d • (1 : Matrix J J K)) t j) i) : Matrix (I ⊕ J) J K) =
      d • physicalPivotCols B C := by
  have hU : B.det • U = -(d • (B.adjugate * C)) := by
    have hh := congrArg (fun N => B.adjugate * N) h
    rw [Matrix.mul_add, ← Matrix.mul_assoc B.adjugate B U, Matrix.adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_zero] at hh
    exact eq_neg_of_add_eq_zero_left hh
  ext i j
  cases i with
  | inl i =>
    have hval := congrFun (congrFun hU i) j
    simpa only [physicalPivotCols, Matrix.of_apply, Matrix.smul_apply, Sum.elim_inl, Matrix.neg_apply,
      smul_eq_mul, mul_neg] using hval
  | inr i =>
    simp only [physicalPivotCols, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Sum.elim_inr]
    rw [← mul_assoc, mul_comm B.det d, mul_assoc]

#print axioms physicalPivotCols_annihilate
#print axioms physicalPivotCols_readback
end RectangularH3.FiveCorePoles
