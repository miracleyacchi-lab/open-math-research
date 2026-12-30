import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Source candidate. Each true private/dual-owner row has a pivot P and
   free Q block. NO duplicated shared row and NO denominator variable.
   Use only after determinant-nonzero witness; polynomial outputs formula
   has same number of free variables as actual row solution space. -/
namespace FAHall2039
open Matrix
open scoped BigOperators
set_option Elab.async false

section Ring
variable {K I J S : Type*}
variable [CommRing K] [Fintype I] [Fintype J] [DecidableEq I]

/-- Exact adjugate chart on any commutative ring, in particular the
    multivariate polynomial ring of the shared Grassmann coordinates. -/
theorem sharedRowChart_ann2039 (P : Matrix I I K) (Q : Matrix I J K)
    (Y : Matrix J S K) :
    P * (-(P.adjugate * (Q*Y))) + Q * (P.det • Y) = 0 := by
  have h : P * (P.adjugate * (Q*Y)) = P.det • (Q*Y) := by
    rw [← Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul]
  rw [Matrix.mul_neg,h,Matrix.mul_smul,neg_add_cancel]


variable {K' : Type*} [CommRing K']

/-- Ring hom specialization of the polynomial coordinates. -/
theorem sharedRowChart_evalFree2039 (f : K→+*K') (P : Matrix I I K)
    (Y : Matrix J S K) :
    (P.det • Y).map f = (P.map f).det • (Y.map f) := by
  ext i j
  change f (P.det * Y i j) = (P.map f).det * f (Y i j)
  rw [map_mul,f.map_det]
  rfl

theorem sharedRowChart_evalPivot2039 (f : K→+*K')
    (P : Matrix I I K) (Q : Matrix I J K) (Y : Matrix J S K) :
    (-(P.adjugate*(Q*Y))).map f =
      -( (P.map f).adjugate*((Q.map f)*(Y.map f))) := by
  have h := f.map_adjugate P
  ext i j
  simp only [Matrix.map_apply,Matrix.neg_apply,Matrix.mul_apply,map_neg,map_sum,map_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [show f (P.adjugate i k) = (P.map f).adjugate i k from congrFun (congrFun h i) k]

end Ring

section Field
variable {K I J S : Type*}
variable [Field K] [Fintype I] [Fintype J] [DecidableEq I]

/-- Every actual row satisfying P A + Q X = 0 at a valid pivot is in
    the preceding polynomial chart. The inverse scalar is used to pick
    an INSTANTIATED free parameter, and never added as a chart variable. -/
theorem sharedRowChart_cover2039 (P : Matrix I I K) (Q : Matrix I J K)
    (A : Matrix I S K) (X : Matrix J S K)
    (hp : P.det ≠ 0) (h : P*A+Q*X=0) :
    ∃ Y : Matrix J S K, X=P.det•Y ∧ A=-(P.adjugate*(Q*Y)) := by
  refine ⟨P.det⁻¹ • X, ?_, ?_⟩
  · rw [smul_smul,mul_inv_cancel₀ hp,one_smul]
  · have hh : P*A=-(Q*X) := by
      calc
        _ = P*A+Q*X-Q*X := by abel
        _ = _ := by rw [h,zero_sub]
    have hA : P.det • A = -(P.adjugate*(Q*X)) := by
      calc
        _ = (P.adjugate*P)*A := by
          rw [Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_assoc,hh,Matrix.mul_neg]
    calc
      A = P.det⁻¹ • (P.det • A) := by
        rw [smul_smul,inv_mul_cancel₀ hp,one_smul]
      _ = P.det⁻¹ • (-(P.adjugate*(Q*X))) := by rw [hA]
      _ = _ := by simp only [smul_neg,Matrix.mul_smul]

end Field
#print axioms sharedRowChart_ann2039
#print axioms sharedRowChart_cover2039
#print axioms sharedRowChart_evalFree2039
#print axioms sharedRowChart_evalPivot2039
end FAHall2039
