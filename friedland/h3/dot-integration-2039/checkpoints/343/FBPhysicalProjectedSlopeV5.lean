import FBPhysicalSlopePrivateIdentityV5
import FBPhysicalSlopeCombineV4

/- Actual final projected slope from the already checked full ambient
   solve, actual private product read, and exact Cartesian extension.
   This module instantiates the three previous lemmas only. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K Mark R B A D O Rad E:Type*} [Field K] [DecidableEq Mark]
variable [Fintype Mark] [Fintype R] [Fintype B] [Fintype A] [Fintype D]
variable [Fintype O] [Fintype Rad] [DecidableEq A] [DecidableEq D] [DecidableEq O]
/-- The final actual direct-sum physical solve, expressed entirely on the
    real original coordinate cells. The common F0 kills actual full radial
    columns including the fixed marks. Every desired record slope s is
    realized together with the actual ordinary radial derivative equation. -/
theorem actual_physical_record_slope
    (ax:Mark⊕R≃A) (bx:Mark⊕B≃D)
    (X:O→A→K) (Y:O→D→K) (Xr:Rad→A→K) (Yr:Rad→D→K)
    (F0:Matrix E (A×D) K) (radZero:F0*(ambientRadial Xr Yr).transpose=0)
    (surF:Function.Surjective F0.mulVec)
    (onto:Function.Surjective (ambientPhysicalMatrix X Y Xr Yr
      (physicalFreeCell ax bx) (physicalPrivateCell ax bx) (physicalOwnerA ax) (physicalOwnerB bx)).mulVec)
    (s:Matrix E (PhysicalRecord Mark R B) K) :
    ∃ G:Matrix E (A×D) K,∃l:AmbientDirection O A D (PhysicalPrivate Mark R B)→K,
      (∀ e i,G e (physicalFixedCell ax bx i)=0) ∧
      (∀ e j,G e (physicalRecordCell ax bx j)+(F0*negativePrivateMotion ax bx l) e j=s e j) ∧
      G*(ambientRadial X Y).transpose+F0*(ambientOrdDerivative X Y l).transpose=0 := by
  classical
  let recP:=physicalRecordProduct ax bx X Y
  let free:=ambientFree X Y (physicalFreeCell ax bx)
  let pA:=physicalOwnerA (B:=B) ax
  let pB:=physicalOwnerB (R:=R) bx
  obtain ⟨freeG,l,eq⟩:=global_actual_projection X Y Xr Yr (physicalFreeCell ax bx)
    (physicalPrivateCell ax bx) pA pB F0 radZero surF onto (-(s*recP.transpose))
  let W:=negativePrivateMotion ax bx l
  have hp:=physical_private_correction_record ax bx X Y F0 l
  have hres:freeG*free.transpose+F0*(ambientOrdDerivative X Y l).transpose-
      (F0*W)*recP.transpose=-(s*recP.transpose) := by
    rw [sub_eq_add_neg,←Matrix.neg_mul]
    change freeG*free.transpose+F0*(ambientOrdDerivative X Y l).transpose+
      (-(F0*negativePrivateMotion ax bx l))*(physicalRecordProduct ax bx X Y).transpose=_
    rw [hp]
    exact eq
  have res:=physical_G_from_projected_eq ax bx (ambientRadial X Y) s (F0*W)
      freeG (F0*(ambientOrdDerivative X Y l).transpose) hres
  obtain ⟨G,gFixed,gRec,gRad⟩:=res
  exact ⟨G,l,gFixed,gRec,gRad⟩

#print axioms actual_physical_record_slope
end RectangularH3.FBOriginalV24
