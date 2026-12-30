import FBPhysicalProjectedDecompV3

/- Exact physical record/free/fixed extension and additive closure. The
   global projected equation is an argument; no nested actual polynomial
   or tangent expression is ever unfolded by simp. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K Mark R B A D O E:Type*} [CommRing K] [DecidableEq Mark]
variable [Fintype Mark] [Fintype R] [Fintype B] [Fintype A] [Fintype D]

def physicalCombinedG (ax:Mark⊕R≃A) (bx:Mark⊕B≃D)
    (Rec:Matrix E (PhysicalRecord Mark R B) K) (Free:Matrix E (R×B) K):
    Matrix E (A×D) K:=fun e u=>
  Sum.elim (fun _=>0) (Sum.elim (Rec e) (Free e)) ((physicalCellEquiv ax bx).symm u)

omit [Fintype Mark] [Fintype R] [Fintype B] [Fintype A] [Fintype D] in
theorem physicalCombinedG_fixed (ax:Mark⊕R≃A) (bx:Mark⊕B≃D)
    (Rec:Matrix E (PhysicalRecord Mark R B) K) (Free:Matrix E (R×B) K) (e:E) (i:Mark):
    physicalCombinedG ax bx Rec Free e (physicalFixedCell ax bx i)=0:=by
  change Sum.elim (fun _=>0) (Sum.elim (Rec e) (Free e))
    ((physicalCellEquiv ax bx).symm ((physicalCellEquiv ax bx) (.inl i)))=0
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype Mark] [Fintype R] [Fintype B] [Fintype A] [Fintype D] in
theorem physicalCombinedG_record (ax:Mark⊕R≃A) (bx:Mark⊕B≃D)
    (Rec:Matrix E (PhysicalRecord Mark R B) K) (Free:Matrix E (R×B) K) (e:E) (j:PhysicalRecord Mark R B):
    physicalCombinedG ax bx Rec Free e (physicalRecordCell ax bx j)=Rec e j:=by
  change Sum.elim (fun _=>0) (Sum.elim (Rec e) (Free e))
    ((physicalCellEquiv ax bx).symm ((physicalCellEquiv ax bx) (.inr (.inl j))))=Rec e j
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype Mark] [Fintype R] [Fintype B] [Fintype A] [Fintype D] in
theorem physicalCombinedG_free (ax:Mark⊕R≃A) (bx:Mark⊕B≃D)
    (Rec:Matrix E (PhysicalRecord Mark R B) K) (Free:Matrix E (R×B) K) (e:E) (j:R×B):
    physicalCombinedG ax bx Rec Free e (physicalFreeCell ax bx j)=Free e j:=by
  change Sum.elim (fun _=>0) (Sum.elim (Rec e) (Free e))
    ((physicalCellEquiv ax bx).symm ((physicalCellEquiv ax bx) (.inr (.inr j))))=Free e j
  rw [Equiv.symm_apply_apply]
  rfl

theorem physical_G_from_projected_eq (ax:Mark⊕R≃A) (bx:Mark⊕B≃D)
    (T:Matrix O (A×D) K) (s fw:Matrix E (PhysicalRecord Mark R B) K)
    (freeG:Matrix E (R×B) K) (ordD:Matrix E O K)
    (hres:freeG*(T.submatrix id (physicalFreeCell ax bx)).transpose+ordD-
      fw*(T.submatrix id (physicalRecordCell ax bx)).transpose=
        -(s*(T.submatrix id (physicalRecordCell ax bx)).transpose)):
    ∃G:Matrix E (A×D) K,
      (∀e i,G e (physicalFixedCell ax bx i)=0) ∧
      (∀e j,G e (physicalRecordCell ax bx j)+fw e j=s e j) ∧
      G*T.transpose+ordD=0:=by
  classical
  let G:=physicalCombinedG ax bx (s-fw) freeG
  have gf:∀e i,G e (physicalFixedCell ax bx i)=0:=
    physicalCombinedG_fixed ax bx (s-fw) freeG
  have gr:∀e j,G e (physicalRecordCell ax bx j)=(s-fw) e j:=
    physicalCombinedG_record ax bx (s-fw) freeG
  have gg:∀e j,G e (physicalFreeCell ax bx j)=freeG e j:=
    physicalCombinedG_free ax bx (s-fw) freeG
  refine ⟨G,gf,?_,?_⟩
  · intro e j
    rw [gr]
    exact sub_add_cancel (s e j) (fw e j)
  · have gm:=physical_cell_mul_decomp ax bx G T (s-fw) freeG gf gr gg
    rw [gm,Matrix.sub_mul]
    exact physical_slope_balance (s*(T.submatrix id (physicalRecordCell ax bx)).transpose)
      (freeG*(T.submatrix id (physicalFreeCell ax bx)).transpose) ordD
      (fw*(T.submatrix id (physicalRecordCell ax bx)).transpose) hres

#print axioms physicalCombinedG_fixed
#print axioms physicalCombinedG_record
#print axioms physicalCombinedG_free
#print axioms physical_G_from_projected_eq
end RectangularH3.FBOriginalV24
