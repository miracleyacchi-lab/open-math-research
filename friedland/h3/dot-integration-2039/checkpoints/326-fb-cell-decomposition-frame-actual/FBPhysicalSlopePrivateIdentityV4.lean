import FBPhysicalSlopeDefinitionsV4

/- Exact restriction of the same actual record products to the private
   physical labels in the shared Cartesian chart. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K Mark R B A D O E:Type*} [Field K] [DecidableEq Mark]
variable [Fintype Mark] [Fintype R] [Fintype B] [Fintype A] [Fintype D]
variable [Fintype O] [DecidableEq A] [DecidableEq D]

theorem physical_private_correction_record
    (ax:Mark⊕R≃A) (bx:Mark⊕B≃D) (X:O→A→K) (Y:O→D→K)
    (F0:Matrix E (A×D) K)
    (l:AmbientDirection O A D (PhysicalPrivate Mark R B)→K) :
    -(F0*negativePrivateMotion ax bx l)*(physicalRecordProduct ax bx X Y).transpose =
      (F0*(ambientPrivateDerivative (physicalOwnerA ax) (physicalOwnerB bx) l).transpose)*
        (ambientPrivateProduct X Y (physicalPrivateCell ax bx)).transpose:=by
  classical
  let V:Matrix (A×D) (PhysicalPrivate Mark R B) K:=
    (ambientPrivateDerivative (physicalOwnerA ax) (physicalOwnerB bx) l).transpose
  let P:=physicalRecordProduct ax bx X Y
  have h:=private_correction_exact (physicalPrivateRecord (K:=Mark) (R:=R) (B:=B)) V F0 P.transpose
  have read:P.transpose.submatrix (physicalPrivateRecord (K:=Mark) (R:=R) (B:=B)) id =
      (ambientPrivateProduct X Y (physicalPrivateCell ax bx)).transpose:=by
    ext p o
    rfl
  rw [read] at h
  exact h

#print axioms physical_private_correction_record
end RectangularH3.FBOriginalV24
