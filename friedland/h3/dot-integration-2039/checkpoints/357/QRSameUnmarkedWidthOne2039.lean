import FBGlobalAmbientPhysicalV5
import FBLocalAmbientEmbeddingV3

/- Same-block SINGLE physical B-coordinate, unmarked. The actual
   ordinary A derivative is a unit column for each original ordinary
   row and physical A coordinate. No inverse, projected quotient, or
   separate source/receiver tuple needed. -/
namespace RectangularH3.FBOriginalV24
open Matrix
variable {K A B O R F P S:Type*} [Field K]
variable [Fintype A] [Fintype B] [Fintype O] [Fintype R] [Fintype F] [Fintype P]
variable [DecidableEq A] [DecidableEq B] [DecidableEq O]

theorem qrSameWidthOneAmbient2039
    (X:O→A→K) (Y:O→B→K) (Xr:R→A→K) (Yr:R→B→K)
    (freeCell:F→A×B) (privateCell:P→A×B) (ownerA:P→A) (ownerB:P→B)
    (blockO:O→S) (blockB:B→S) (i:S)
    (uniqueB:∀b b',blockB b=i→blockB b'=i→b=b')
    (yOne:∀o b,blockO o=i→blockB b=i→Y o b=1):
    Function.Surjective (ambientSlice (ambientRowTag blockO blockB)
      (ambientPhysicalMatrix X Y Xr Yr freeCell privateCell ownerA ownerB) (i,i)).mulVec := by
  classical
  let T:=TaggedRows (ambientRowTag blockO blockB) (i,i)
  let col:T→AmbientColumn O A B R F P:=fun z=>.inr (.inr (.inr (.inl (z.val.1,z.val.2.1))))
  let M:=ambientPhysicalMatrix X Y Xr Yr freeCell privateCell ownerA ownerB
  have rd (z w:T):M z.val (col w)=(1:Matrix T T K) z w := by
    have hz:blockO z.val.1=i:=congrArg Prod.fst z.property
    have hw:blockO w.val.1=i:=congrArg Prod.fst w.property
    have bz:blockB z.val.2.2=i:=congrArg Prod.snd z.property
    have bw:blockB w.val.2.2=i:=congrArg Prod.snd w.property
    have eqB:z.val.2.2=w.val.2.2:=uniqueB _ _ bz bw
    have eh:(z=w) ↔ z.val.1=w.val.1 ∧ z.val.2.1=w.val.2.1 := by
      constructor
      · intro e; subst w; exact ⟨rfl,rfl⟩
      · rintro ⟨ho,ha⟩
        apply Subtype.ext
        exact Prod.ext ho (Prod.ext ha eqB)
    change (if z.val.1=w.val.1 then (if z.val.2.1=w.val.2.1 then 1 else 0)*
      Y w.val.1 z.val.2.2 else 0)=_
    rw [yOne _ _ hw bz]
    by_cases ho:z.val.1=w.val.1 <;> by_cases ha:z.val.2.1=w.val.2.1 <;> simp [ho,ha,Matrix.one_apply,eh]
  apply ambient_slice_onto_of_local (ambientRowTag blockO blockB) (i,i) M
    (1:Matrix T T K) (Equiv.refl T) col
  · intro z w
    exact (rd z w).symm
  · intro w
    exact ⟨w,by simp⟩

#print axioms qrSameWidthOneAmbient2039
end RectangularH3.FBOriginalV24
