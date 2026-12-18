import SplitPilotNestedPoly162
import SplitPilotUnitCommon162

namespace RectangularH3.SmallWide.Split162.Pilot
open Matrix MvPolynomial RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split159
noncomputable section

def rows31 (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E₂ : Fin 39 ⊕ Fin 27 ≃ Fin 66)
    (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) :
    Option (Fin 30) → Matrix (Fin 27) (Fin 27) P
  | none => nestedMatrix9 E₁ E₂ E
  | some s => unitMatrix E₂ s

/-- Thirty distinct unit seats and the first genuine nested seat have full
middle rank at a single raw middle tuple. The nonvanishing gate may be
chosen after fixing all the chart indices. -/
theorem pilot31_common_middle :
    ∃ E₁ E₂ E, ∀ den : P, den ≠ 0 →
      ∃ p : RawVar 593 66 → ℂ, eval p den ≠ 0 ∧
        ∀ s, Function.Surjective (((rows31 E₁ E₂ E s).map (eval p)).mulVec) := by
  obtain ⟨E₁,E₂,E,p,h⟩ := nested9_local_matrix
  refine ⟨E₁,E₂,E,fun den hd => normalized_common_receiver_open (rows31 E₁ E₂ E) ?_ hd⟩
  intro s
  cases s with
  | none => exact ⟨p,h⟩
  | some i =>
    obtain ⟨q,hh⟩ := unit30_local i E₂
    refine ⟨q,?_⟩
    change Function.Surjective ⇑(((unitMatrix E₂ i).map (eval q)).mulVecLin)
    apply LinearMap.range_eq_top.mp
    rw [Matrix.range_mulVecLin, show ((unitMatrix E₂ i).map (eval q)).col = _ from funext (unitMatrix_col E₂ i q)]
    exact hh

#print axioms pilot31_common_middle
end
end RectangularH3.SmallWide.Split162.Pilot
