import FAV24CyclicKernel2039
import Mathlib.LinearAlgebra.Matrix.Adjugate
open Matrix
namespace RectangularH3.FA2039S
variable {R G J I : Type*} [CommRing R] [Fintype J] [Fintype I] [DecidableEq I]
def incKernel (A : Matrix I I R) (C : Matrix J I R) (d : J→R) (v : I→R) : J→R :=
  A.det • d - C.mulVec (A.adjugate.mulVec v)
theorem incAdjPure (M : Matrix G J R) (C : Matrix J I R) (F : Matrix G I R)
 (A : Matrix I I R) (hC : M*C=F*A) : M*(C*A.adjugate)=A.det • F := by
  rw [←Matrix.mul_assoc,hC,Matrix.mul_assoc,Matrix.mul_adjugate]
  simp [Matrix.mul_smul]
theorem incAdjCancel (M : Matrix G J R) (C : Matrix J I R) (F : Matrix G I R)
 (A : Matrix I I R) (d:J→R) (v:I→R) (hC:M*C=F*A) (hd:M.mulVec d=F.mulVec v) :
 M.mulVec (incKernel A C d v)=0 := by
  have h : M.mulVec (C.mulVec (A.adjugate.mulVec v))=A.det • (F.mulVec v) := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc,incAdjPure M C F A hC,Matrix.smul_mulVec]
  rw [incKernel,Matrix.mulVec_sub,Matrix.mulVec_smul,hd,h,sub_self]
#print axioms incAdjPure
#print axioms incAdjCancel
end RectangularH3.FA2039S
