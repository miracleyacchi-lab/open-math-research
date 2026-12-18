import SplitReceiver36_164
import SplitSeatLabel39_164
import SplitPilotNestedPoly2527_164

namespace RectangularH3.SmallWide.Split164
open Matrix MvPolynomial RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split162.Pilot
open RectangularH3.SmallWide.Split164.Pilot2527
noncomputable section

def receiver39 (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E₂ : RecFrame)
    (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) (D : DonorFrame) :
    Seat39 → Matrix (Fin 27) (Fin 27) RectangularH3.SmallWide.Split162.Pilot.P :=
  Sum.elim (fun h => nestedMatrix13 h E₁ E₂ E)
    (Sum.elim (fun t => nestedMatrix t E₂ D) (unitMatrix E₂))

/-- Receiver 0: all 39 fixed middle matrices have full rank at one tuple,
with all chosen frame indices fixed and any prescribed nonzero gate. -/
theorem receiver39_common_middle :
    ∃ E₁ E₂ E D, ∀ den : RectangularH3.SmallWide.Split162.Pilot.P, den ≠ 0 →
      ∃ p : RawVar 593 66 → ℂ, eval p den ≠ 0 ∧
        ∀ j, Function.Surjective (((receiver39 E₁ E₂ E D j).map (eval p)).mulVec) := by
  obtain ⟨E₁,E₂,E,_,h⟩ := six_local_matrices13
  obtain ⟨D,_,hD⟩ := nested_2527_local_matrices E₂
  refine ⟨E₁,E₂,E,D,fun den hd => normalized_common_receiver_open (receiver39 E₁ E₂ E D) ?_ hd⟩
  intro s
  rcases s with j|(t|i)
  · exact h j
  · obtain ⟨p,hp⟩ := hD t
    refine ⟨p,?_⟩
    change Function.Surjective ((nestedMatrix t E₂ D).map (eval p)).mulVec
    rw [hp]
    exact fun x => ⟨x,Matrix.one_mulVec x⟩
  · obtain ⟨q,hh⟩ := unit30_local i E₂
    refine ⟨q,?_⟩
    change Function.Surjective ⇑(((unitMatrix E₂ i).map (eval q)).mulVecLin)
    apply LinearMap.range_eq_top.mp
    rw [Matrix.range_mulVecLin, show ((unitMatrix E₂ i).map (eval q)).col = _ from funext (unitMatrix_col E₂ i q)]
    exact hh

#print axioms receiver39_common_middle
end
end RectangularH3.SmallWide.Split164
