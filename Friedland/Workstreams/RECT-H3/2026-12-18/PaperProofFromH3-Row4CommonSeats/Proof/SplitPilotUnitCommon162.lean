import SplitPilotUnit0_162
import SplitCommonFixedThird162

namespace RectangularH3.SmallWide.Split162.Pilot
open Matrix MvPolynomial Submodule
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split159
open RectangularH3.FirstAxes.SixOne
noncomputable section

abbrev own : Fin 39 ↪ Fin 593 := Fin.castLEEmb (by decide)

def unitMatrix (E : Fin 39 ⊕ Fin 27 ≃ Fin 66) (s : Fin 30) :
    Matrix (Fin 27) (Fin 27) (MvPolynomial (RawVar 593 66) ℂ) :=
  (markRows (unitMarks s) * polyHead (b:=66) E (markRows own))ᵀ

theorem unitMatrix_col (E : Fin 39 ⊕ Fin 27 ≃ Fin 66) (s : Fin 30)
    (p : RawVar 593 66 → ℂ) (j : Fin 27) :
    ((unitMatrix E s).map (eval p)).col j = vecMul (fun i => p (unitMarks s j,i))
      ((polyHead (b:=66) E (markRows own)).map (eval p)) := by
  funext i
  change eval p (((markRows (unitMarks s) * polyHead (b:=66) E (markRows own)) :
    Matrix (Fin 27) (Fin 27) (MvPolynomial (RawVar 593 66) ℂ)) j i) = _
  rw [Matrix.mul_apply,Matrix.vecMul,dotProduct,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul]
  simp only [markRows,rawPoly,eval_X,Matrix.map_apply]

/-- All thirty unit-only seats of the first receiver have full middle
rank at one common middle configuration, off every prescribed nonzero
polynomial gate. The nine nested seats are not premises or conclusions. -/
theorem unit30_common_middle (E : Fin 39 ⊕ Fin 27 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ p : RawVar 593 66 → ℂ, eval p den ≠ 0 ∧
      ∀ s : Fin 30, span ℂ (Set.range (fun j : Fin 27 =>
        vecMul (fun i => p (unitMarks s j,i))
          ((polyHead (b:=66) E (markRows own)).map (eval p))))=⊤ := by
  have hs : ∀ s, ∃ p : RawVar 593 66 → ℂ,
      Function.Surjective (((unitMatrix E s).map (eval p)).mulVec) := by
    intro s
    obtain ⟨p,h⟩ := unit30_local s E
    refine ⟨p,?_⟩
    change Function.Surjective ⇑(((unitMatrix E s).map (eval p)).mulVecLin)
    apply LinearMap.range_eq_top.mp
    rw [Matrix.range_mulVecLin, show ((unitMatrix E s).map (eval p)).col = _ from funext (unitMatrix_col E s p)]
    exact h
  obtain ⟨p,hp,h⟩ := normalized_common_receiver_open (unitMatrix E) hs hd
  refine ⟨p,hp,fun s => ?_⟩
  have hh : LinearMap.range (((unitMatrix E s).map (eval p)).mulVecLin) = ⊤ :=
    LinearMap.range_eq_top.mpr (h s)
  rw [Matrix.range_mulVecLin, show ((unitMatrix E s).map (eval p)).col = _ from funext (unitMatrix_col E s p)] at hh
  exact hh

#print axioms unit30_common_middle
end
end RectangularH3.SmallWide.Split162.Pilot
