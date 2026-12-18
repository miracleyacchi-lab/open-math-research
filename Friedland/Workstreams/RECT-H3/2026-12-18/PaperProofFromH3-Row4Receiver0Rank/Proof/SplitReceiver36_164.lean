import SplitOwner13Poly164
import SplitPilotUnitCommon162

namespace RectangularH3.SmallWide.Split164
open Matrix MvPolynomial RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split162.Pilot
noncomputable section

def receiver36 (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E₂ : Fin 39 ⊕ Fin 27 ≃ Fin 66)
    (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) :
    Fin 6 ⊕ Fin 30 → Matrix (Fin 27) (Fin 27) P :=
  Sum.elim (fun h => nestedMatrix13 h E₁ E₂ E) (unitMatrix E₂)

/-- All six owner-13 nested seats and all thirty unit-only seats have
full middle rank at a single raw tuple preserving arbitrary chart gates. -/
theorem receiver36_common_middle :
    ∃ E₁ E₂ E, ∀ den : P, den ≠ 0 →
      ∃ p : RawVar 593 66 → ℂ, eval p den ≠ 0 ∧
        ∀ j, Function.Surjective (((receiver36 E₁ E₂ E j).map (eval p)).mulVec) := by
  obtain ⟨E₁,E₂,E,_,h⟩ := six_local_matrices13
  refine ⟨E₁,E₂,E,fun den hd => normalized_common_receiver_open (receiver36 E₁ E₂ E) ?_ hd⟩
  intro s
  cases s with
  | inl j => exact h j
  | inr i =>
    obtain ⟨q,hh⟩ := unit30_local i E₂
    refine ⟨q,?_⟩
    change Function.Surjective ⇑(((unitMatrix E₂ i).map (eval q)).mulVecLin)
    apply LinearMap.range_eq_top.mp
    rw [Matrix.range_mulVecLin, show ((unitMatrix E₂ i).map (eval q)).col = _ from funext (unitMatrix_col E₂ i q)]
    exact hh

#print axioms receiver36_common_middle
end
end RectangularH3.SmallWide.Split164
