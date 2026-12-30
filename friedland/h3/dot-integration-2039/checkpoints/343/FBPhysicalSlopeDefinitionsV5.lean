import FBPhysicalProjectedDecompV3
import FBGlobalAmbientProjectionV6
import FBFullPrivateExtensionV3

/- Final true infinitesimal equation on the original Cartesian cell basis.
   One global ambient onto + genuine radial quotient gives every actual
   record slope. Private motion is exactly negative of the auxiliary
   correction; shared and fixed marks have no artificial velocities. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K Mark R B A D O Rad E:Type*} [Field K] [DecidableEq Mark]
variable [Fintype Mark] [Fintype R] [Fintype B] [Fintype A] [Fintype D]
variable [Fintype O] [Fintype Rad] [DecidableEq A] [DecidableEq D] [DecidableEq O]

/-- Actual record/product coefficient matrix on the genuine private and
    shared record cells, relative to the common true ordinary tuple. -/
def physicalRecordProduct (ax:Mark⊕R≃A) (bx:Mark⊕B≃D)
    (X:O→A→K) (Y:O→D→K):Matrix O (PhysicalRecord Mark R B) K:=
  (ambientRadial X Y).submatrix id (physicalRecordCell ax bx)

/-- One genuine owner pair for each actual original private row. -/
def physicalOwnerA (ax:Mark⊕R≃A) (p:PhysicalPrivate Mark R B):A:=ax (.inl (physicalPrivateOwner p))
def physicalOwnerB (bx:Mark⊕B≃D) (p:PhysicalPrivate Mark R B):D:=bx (.inl (physicalPrivateOwner p))

/-- True negative private row motion, extended by zero on all literal
    shared crossings. This is exactly the actual arm derivative, not a
    synthetic normal variation. -/
noncomputable def negativePrivateMotion (ax:Mark⊕R≃A) (bx:Mark⊕B≃D)
    (l:AmbientDirection O A D (PhysicalPrivate Mark R B)→K):
    Matrix (A×D) (PhysicalRecord Mark R B) K := by
  classical
  exact -((ambientPrivateDerivative (physicalOwnerA ax) (physicalOwnerB bx) l).transpose*
      (privateInc (K:=K) (physicalPrivateRecord (K:=Mark) (R:=R) (B:=B))).transpose)

#print axioms physicalRecordProduct
#print axioms physicalOwnerA
#print axioms physicalOwnerB
#print axioms negativePrivateMotion
end RectangularH3.FBOriginalV24
