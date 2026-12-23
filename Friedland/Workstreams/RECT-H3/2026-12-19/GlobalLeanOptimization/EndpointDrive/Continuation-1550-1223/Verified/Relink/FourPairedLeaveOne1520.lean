import FourMarkedFrameCore1405
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- The actual weight used in V24 §6.21, when each component is nonzero,
permits removing any one marked source column without losing the B0
span. The correction uses the same Y and same kernel weight. -/
theorem paired_leave_one_surjective1520 {b M:ℕ}
    (Y:Matrix (Fin b) (Fin M) ℂ) (hY:Function.Surjective Y.mulVec)
    (w:Fin M→ℂ) (hw:Y.mulVec w=0) (hn:∀i,w i≠0) :
    ∀i:Fin M,∀z:Fin b→ℂ,∃v:Fin M→ℂ,v i=0 ∧ Y.mulVec v=z := by
  intro i z
  obtain ⟨u,hu⟩:=hY z
  let v:=u-(u i/w i)•w
  refine ⟨v,?_,?_⟩
  · change u i-u i/w i*w i=0
    rw [div_mul_cancel₀ _ (hn i),sub_self]
  · change Y.mulVecLin (u-(u i/w i)•w)=z
    rw [map_sub,map_smul,show Y.mulVecLin u=z from hu,show Y.mulVecLin w=0 from hw,smul_zero,sub_zero]

#print axioms paired_leave_one_surjective1520
end
end RectangularH3.Four.V24
