import FourMarkedFrameCore1405
import FourMarkedShapeCore1405
namespace RectangularH3.Four.V24
open RectangularH3.EvenDivisor
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section
/-- The exact original coefficient frame: Y spans its full b rows, every
mark weight is in ker Y, and the completed divided difference sees exactly
the specified old row-mark distance. -/
theorem paper_marked_frame1405 {e D m:ℕ} (W:Fin D→ℕ)
    (hm:e+(∑ i,W i)+D=m) (t:Fin m→ℂ) (ht:Function.Injective t) :
    ∃ (Y:Matrix (PaperRows1405 e D W) (Fin m) ℂ) (w:Fin D→Fin m→ℂ),
      Function.Surjective Y.mulVec ∧
      (∀x i,Y x i=paperP1302 t (paperRowNat1405 W x) (t i)) ∧
      (∀ j,Y.mulVec (w j)=0) ∧
      (∀ j i x u,u-1≤paperMarkNat1405 e W j →
        markedMoment1405 t Y w u j i x =
          if paperRowNat1405 W x≤paperMarkNat1405 e W j ∧
            paperMarkNat1405 e W j-paperRowNat1405 W x<u
          then t i^(u-1-(paperMarkNat1405 e W j-paperRowNat1405 W x)) else 0) := by
  classical
  obtain ⟨row,mark,hrow,hmark,hdis⟩:=paper_mark_roster1405 W hm
  obtain ⟨Y,w,hY,hRead,hw,hDiv⟩:=paper_marked_frame_core1405 row mark hdis t ht
  exact ⟨Y,w,hY,by simpa only [hrow] using hRead,hw,by simpa only [hmark,hrow] using hDiv⟩

#print axioms paper_marked_frame1405
end
end RectangularH3.Four.V24
