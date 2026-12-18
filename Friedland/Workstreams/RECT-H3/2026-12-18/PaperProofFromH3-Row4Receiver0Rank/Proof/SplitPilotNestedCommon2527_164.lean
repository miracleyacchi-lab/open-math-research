import SplitPilotNestedPoly2527_164
import SplitPilot31Common162

namespace RectangularH3.SmallWide.Split164.Pilot2527
open Matrix MvPolynomial RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split154 RectangularH3.Packet
noncomputable section
/-- Three 27-column nested matrices share one raw mark tuple with any
specified nonzero chart gate. The receiver quotient indices are fixed
before the polynomial point is chosen. -/
theorem nested_2527_common_middle (D : RecFrame) :
    ∃ E : DonorFrame, (∀ j,outPart E j=fixed j) ∧
    ∀ den : P, den≠0 → ∃ p : RawVar 593 66 → ℂ, eval p den≠0 ∧
      ∀ t : Fin 3, Function.Surjective (((nestedMatrix t D E).map (eval p)).mulVec) := by
  obtain ⟨E,hE,hl⟩ := nested_2527_local_matrices D
  refine ⟨E,hE,fun den hd =>
    RectangularH3.FirstAxes.SixOne.normalized_common_receiver_open
      (fun t : Fin 3 => nestedMatrix t D E) ?_ hd⟩
  intro t
  obtain ⟨p,h⟩ := hl t
  exact ⟨p,by rw [h]; intro x; exact ⟨x,Matrix.one_mulVec x⟩⟩

#print axioms nested_2527_common_middle


end
end RectangularH3.SmallWide.Split164.Pilot2527
