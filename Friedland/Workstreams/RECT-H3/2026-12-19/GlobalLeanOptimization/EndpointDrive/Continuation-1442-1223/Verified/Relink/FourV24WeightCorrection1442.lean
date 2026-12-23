import FourV24PencilCorrection1225
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Same polynomial Cramer kernel correction as pencilCorrection1225,
using the fixed right-inverse columns at the known source witness
rather than insisting on an additional coordinate pivot. -/
def sideCorrectWeight1442 {K:Type*} [CommRing K] {b m:ℕ}
    (Y:Matrix (Fin b) (Fin m) K) (B:Matrix (Fin m) (Fin b) K) (w:Fin m→K) : Fin m→K :=
  (Y*B).det • w-B.mulVec ((Y*B).adjugate.mulVec (Y.mulVec w))

theorem sideCorrectWeight_kernel1442 {K:Type*} [CommRing K] {b m:ℕ}
    (Y:Matrix (Fin b) (Fin m) K) (B:Matrix (Fin m) (Fin b) K) (w:Fin m→K) :
    Y.mulVec (sideCorrectWeight1442 Y B w)=0 := by
  unfold sideCorrectWeight1442
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,sub_self]

theorem sideCorrectWeight_fixed1442 {K:Type*} [CommRing K] {b m:ℕ}
    (Y:Matrix (Fin b) (Fin m) K) (B:Matrix (Fin m) (Fin b) K) (w:Fin m→K)
    (hB:Y*B=1) (hw:Y.mulVec w=0) :
    sideCorrectWeight1442 Y B w=w := by
  simp only [sideCorrectWeight1442,hB,Matrix.det_one,one_smul,hw,Matrix.mulVec_zero,sub_zero]

theorem sideCorrectWeight_map1442 {K L:Type*} [CommRing K] [CommRing L] {b m:ℕ}
    (f:K→+*L) (Y:Matrix (Fin b) (Fin m) K) (B:Matrix (Fin m) (Fin b) K) (w:Fin m→K) :
    (fun i=>f (sideCorrectWeight1442 Y B w i))=
      sideCorrectWeight1442 (Y.map f) (B.map f) (f∘w) := by
  funext i
  simp only [sideCorrectWeight1442,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,Function.comp_apply]
  rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul]
  congr 1
  have h1 : f∘(Y.mulVec w)=(Y.map f).mulVec (f∘w) := by
    funext i
    exact RingHom.map_mulVec f Y w i
  have h2 : f∘((Y*B).adjugate.mulVec (Y.mulVec w))=
      ((Y.map f)*(B.map f)).adjugate.mulVec ((Y.map f).mulVec (f∘w)) := by
    funext i
    change f (((Y*B).adjugate.mulVec (Y.mulVec w)) i)=_
    rw [RingHom.map_mulVec]
    have hadj:((Y*B).adjugate).map f=((Y*B).map f).adjugate:=RingHom.map_adjugate f _
    rw [hadj,Matrix.map_mul,h1]
  rw [RingHom.map_mulVec,h2]

#print axioms sideCorrectWeight_kernel1442
#print axioms sideCorrectWeight_fixed1442
#print axioms sideCorrectWeight_map1442
end
end RectangularH3.Four.V24
