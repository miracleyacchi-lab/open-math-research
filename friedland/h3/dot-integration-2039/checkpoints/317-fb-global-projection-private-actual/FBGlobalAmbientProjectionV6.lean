import FBGlobalAmbientValuesV7

/- Take the true GLOBAL quotient just once, after common supported ambient
   onto. This avoids all receiver-by-receiver quotient basis transport. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K A B O R F P E:Type*} [Field K]
variable [Fintype A] [Fintype B] [Fintype O] [Fintype R] [Fintype F] [Fintype P]
variable [DecidableEq A] [DecidableEq B] [DecidableEq O]

/-- Actual full ambient onto gives the precise linearized quotient
    equation for every target residual, with just one global quotient F0
    killing the actual radial rows. The private derivative here is the
    positive auxiliary correction; actual private motion is its negative. -/
theorem global_actual_projection
    (X:O→A→K) (Y:O→B→K) (Xr:R→A→K) (Yr:R→B→K)
    (freeCell:F→A×B) (privateCell:P→A×B) (ownerA:P→A) (ownerB:P→B)
    (F0:Matrix E (A×B) K) (radZero:F0*(ambientRadial Xr Yr).transpose=0)
    (surF:Function.Surjective F0.mulVec)
    (onto:Function.Surjective (ambientPhysicalMatrix X Y Xr Yr freeCell privateCell ownerA ownerB).mulVec)
    (T:Matrix E O K) :
    ∃ Gfree:Matrix E F K,∃l:AmbientDirection O A B P→K,
      Gfree*(ambientFree X Y freeCell).transpose+
      F0*(ambientOrdDerivative X Y l).transpose+
      (F0*(ambientPrivateDerivative ownerA ownerB l).transpose)*(ambientPrivateProduct X Y privateCell).transpose=T := by
  classical
  choose z hz using fun o:O=>surF (fun e=>T e o)
  let Z:Matrix (A×B) O K:=fun ab o=>z o ab
  have hZ:F0*Z=T:=by
    ext e o
    exact congrFun (hz o) e
  obtain ⟨v,w,l,h⟩:=augmentMatrix_formula_of_surjective
    (ambientFree X Y freeCell) (ambientRadial Xr Yr)
    (ambientCorrection X Y privateCell ownerA ownerB) onto Z.transpose
  rw [ambient_correction_sum_exact] at h
  refine ⟨F0*v.transpose,l,?_⟩
  have hT:=congrArg (fun M:Matrix O (A×B) K=>F0*M.transpose) h
  rw [Matrix.transpose_transpose,hZ] at hT
  simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.mul_add,←Matrix.mul_assoc] at hT
  rw [radZero,Matrix.zero_mul,add_zero] at hT
  simpa only [add_assoc] using hT

#print axioms global_actual_projection
end RectangularH3.FBOriginalV24
