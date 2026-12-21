import CyclicCofactorRead2342

namespace RectangularH3.G29OneTarget
open Matrix
open scoped BigOperators

theorem native_cofactor_complete_of_det0005 (t : RawYZ2320 → ℂ) (i : Fin 25)
    (hdet : (nativePivot2320 (fun p l => t (rawYIndex2320 p l)) i).det ≠ 0)
    (u : Fin (M i.val) → ℂ)
    (hrel : ∃ v : EIdx2320 i → ℂ, ∀ l : Fin 47,
      (∑ j, t (rawYIndex2320 (nativeLabel (ownerNext2320 i) j) l) * v j) +
        (∑ j, t (rawYIndex2320 (nativeLabel i j) l) * u j) = 0) :
    ∃ w : JIdx2320 i → ℂ, u = nativeWeight2320 (fun p l => t (rawYIndex2320 p l)) i w := by
  let Y : Fin 608 → Fin 47 → ℂ := fun p l => t (rawYIndex2320 p l)
  obtain ⟨v,hv⟩ := hrel
  let u' := u ∘ ownSplit2320 i
  have he : (ynMatrix2320 Y i).mulVec v +
      (Matrix.fromCols (yiPivotMatrix2320 Y i) (yiFreeMatrix2320 Y i)).mulVec u' = 0 := by
    funext l
    have hform : (Matrix.fromCols (yiPivotMatrix2320 Y i) (yiFreeMatrix2320 Y i)).mulVec u' l =
        (∑ j, Y (nativeLabel i j) (pivotRows2320 i l) * u j) := by
      rw [← (ownSplit2320 i).sum_comp]
      apply Finset.sum_congr rfl
      intro j _
      rcases j with j|j <;> rfl
    change ((ynMatrix2320 Y i).mulVec v l) +
      (Matrix.fromCols (yiPivotMatrix2320 Y i) (yiFreeMatrix2320 Y i)).mulVec u' l = 0
    rw [hform]
    exact hv (pivotRows2320 i l)
  obtain ⟨w,hw⟩ := cofactor_own_complete2320 (ynMatrix2320 Y i) (yiPivotMatrix2320 Y i)
    (yiFreeMatrix2320 Y i) hdet u' ⟨v,he⟩
  refine ⟨w,?_⟩
  funext j
  have hc := congrFun hw ((ownSplit2320 i).symm j)
  simpa only [u', Function.comp_apply, Equiv.apply_symm_apply, nativeWeight2320] using hc

#print axioms native_cofactor_complete_of_det0005
end RectangularH3.G29OneTarget
