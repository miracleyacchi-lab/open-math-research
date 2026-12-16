import PaperSmallSlotCurve65

open scoped Polynomial
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.PaperArc65

noncomputable def curveRecord (w : Moves) (t : ℂ) : Moves :=
  arcAt (curveCore w) (curveSlot w) t

theorem curveRecord_solves (w : Moves) {t : ℂ}
    (h : (curveCore w).det.eval t ≠ 0) :
    (∀ i, evalPsi (curveRecord w t) (markedPoint i) = 0) ∧
    (∀ j, evalPsi (curveRecord w t) (movedPoint j ((t • w) j)) = 0) := by
  constructor
  · exact fun i => evalPsi_mark _ i
  · have he : jointF (curveRecord w t) (t • w) = 0 := by
      rw [jointF_curve]
      exact arc_solves (curveCore w) (curveSlot w) t h
    intro j
    exact congrFun he j

#print axioms curveRecord_solves
end RectangularH3.Paper.SmallSeam
