import WidthActiveRow1338
import WidthOldEdgeRead1140
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators
variable {E A : Type*}
  [Fintype A] [DecidableEq A]
def edgeInc1405 (f g : E→A) (i : A) (e : E) : Prop := i=f e∨i=g e

instance edgeIncDec1405 (f g : E→A) : DecidableRel (edgeInc1405 f g) :=
  fun i e=>inferInstanceAs (Decidable (i=f e∨i=g e))

def otherEnd1405 (f g : E→A) (i : A) (e : E) : A :=
  if i=f e then g e else f e

omit [Fintype A] in
theorem otherEnd_distinct1405 (f g : E→A) (hfg : ∀ e,f e≠g e)
    (i : A) (e : {e // edgeInc1405 f g i e}) :
    otherEnd1405 f g i e.val≠i := by
  rcases e with ⟨e,he⟩
  rcases he with h|h
  · simp [otherEnd1405,h,(hfg e).symm]
  · simp [otherEnd1405,h,(hfg e).symm,hfg e]

/-- The actual sparse scalar readback of a normalized old velocity. -/
theorem edge_normalized_sum1405 (f g : E→A) (hfg : ∀ e,f e≠g e)
    (s : A→ℂ) (hs : Function.Injective s)
    (i : A) (e : {e // edgeInc1405 f g i e}) (F : A→ℂ) :
    (∑ j,(if j=f e.val then 1 else if j=g e.val then 1 else 0)*
      (((s (otherEnd1405 f g i e.val)-s j)/
        (s (otherEnd1405 f g i e.val)-s i))*F j))=F i := by
  rcases e with ⟨e,he⟩
  simp only
  rw [edge_sum1140 _ _ (hfg e)]
  rcases he with h|h
  · rw [h]
    have hne : s (g e)-s (f e)≠0 :=
      sub_ne_zero.mpr (fun hh=>hfg e (hs hh.symm))
    simp [otherEnd1405,hne]
  · rw [h]
    have hne : s (f e)-s (g e)≠0 :=
      sub_ne_zero.mpr (fun hh=>hfg e (hs hh))
    simp [otherEnd1405,(hfg e).symm,hne]

#print axioms otherEnd_distinct1405
#print axioms edge_normalized_sum1405
end RectangularH3.WidthStep
