import FBPhysicalCellPartitionV2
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
    Matrix (A×D) (PhysicalRecord Mark R B) K :=
  -((ambientPrivateDerivative (physicalOwnerA ax) (physicalOwnerB bx) l).transpose*
      (privateInc (K:=K) (physicalPrivateRecord (K:=Mark) (R:=R) (B:=B))).transpose)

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
  let V:Matrix (A×D) (PhysicalPrivate Mark R B) K:=(ambientPrivateDerivative pA pB l).transpose
  have hp:-(F0*W)*recP.transpose=(F0*V)*(ambientPrivateProduct X Y (physicalPrivateCell ax bx)).transpose := by
    have h:=private_correction_exact (physicalPrivateRecord (K:=Mark) (R:=R) (B:=B)) V F0 recP.transpose
    exact h
  have hres:freeG*free.transpose+F0*(ambientOrdDerivative X Y l).transpose-
      (F0*W)*recP.transpose=-(s*recP.transpose) := by
    rw [sub_eq_add_neg,←Matrix.neg_mul,hp]
    exact eq
  let coord:=physicalCellEquiv ax bx
  let G:Matrix E (A×D) K:=fun e u=>match coord.symm u with
    | .inl _=>0
    | .inr (.inl j)=>s e j-(F0*W) e j
    | .inr (.inr j)=>freeG e j
  have gFixed (e:E) (i:Mark):G e (physicalFixedCell ax bx i)=0 := by
    simp [G,coord,physicalFixedCell]
  have gRec (e:E) (j:PhysicalRecord Mark R B):G e (physicalRecordCell ax bx j)=s e j-(F0*W) e j := by
    simp [G,coord,physicalRecordCell]
  have gFree (e:E) (j:R×B):G e (physicalFreeCell ax bx j)=freeG e j := by
    simp [G,coord,physicalFreeCell]
  refine ⟨G,l,gFixed,?_,?_⟩
  · intro e j
    change G e (physicalRecordCell ax bx j)+(F0*W) e j=s e j
    rw [gRec,sub_add_cancel]
  have gm:G*(ambientRadial X Y).transpose=(s-F0*W)*recP.transpose+freeG*free.transpose := by
    ext e o
    change (∑ u:A×D,G e u*(ambientRadial X Y) o u)=_
    rw [←Equiv.sum_comp coord (fun u=>G e u*(ambientRadial X Y) o u)]
    simp only [PhysicalCellSet,Fintype.sum_sum_type,Matrix.add_apply,Matrix.mul_apply,Matrix.sub_apply,
      Matrix.transpose_apply,physicalFixedCell,physicalRecordCell,physicalFreeCell,coord,recP,
      physicalRecordProduct,Matrix.submatrix_apply,id_eq,free,ambientFree,ambientRadial]
    have gf (i:Mark):G e (physicalCellEquiv ax bx (.inl i))=0:=gFixed e i
    have gr (j:PhysicalRecord Mark R B):G e (physicalCellEquiv ax bx (.inr (.inl j)))=s e j-(F0*W) e j:=gRec e j
    have gg (j:R×B):G e (physicalCellEquiv ax bx (.inr (.inr j)))=freeG e j:=gFree e j
    simp only [gf,gr,gg,zero_mul,Finset.sum_const_zero,zero_add]
    <;> apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
  rw [gm,Matrix.sub_mul]
  have h:=congrArg (fun M:Matrix E O K=>M+s*recP.transpose) hres
  rw [neg_add_cancel] at h
  rw [←h]
  abel

#print axioms actual_physical_record_slope
end RectangularH3.FBOriginalV24
