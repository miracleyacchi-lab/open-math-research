import CyclicRawHeadData2342
import CyclicNativeCofactors2320
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.G29OneTarget
open Matrix
open scoped BigOperators

theorem next_y_union_from_native_pivot2342 (t : RawYZ2320 → ℂ) (h : G29RawFrame2320 t)
    (i : Fin 25) :
    Submodule.span ℂ (Set.range (Sum.elim (yBank2320 t (ownerNext2320 i)) (yBank2320 t i))) = ⊤ := by
  let P := nativePivot2320 (fun p l => t (rawYIndex2320 p l)) i
  have hP : Function.Surjective P.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp (native_pivot_injective2320 t h i))
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨v,hv⟩ := hP (fun l => y (pivotRows2320 i l))
  have he : (∑ j, v j • (fun l => t (rawYIndex2320 (yLabels2320 i (firstOwn2320 i) j) l))) = y := by
    funext l
    have hl := congrFun hv ((pivotRows2320 i).symm l)
    simp only [Equiv.apply_symm_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hl ⊢
    rw [← hl]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    rcases j with j|j <;> simp [P,nativePivot2320,pivotBank2320,ynMatrix2320,yiPivotMatrix2320,
      yLabels2320,twoNative2320,Matrix.fromCols,firstOwn2320]
  rw [← he]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  rcases j with j|j
  · exact ⟨.inl j,rfl⟩
  · exact ⟨.inr (firstOwn2320 i j),rfl⟩

theorem own_prev_y_union_spans2320 (t : RawYZ2320 → ℂ) (h : G29RawFrame2320 t) (g : Fin 25) :
    Submodule.span ℂ (Set.range (Sum.elim (yBank2320 t g) (yBank2320 t (ownerPrev2320 g)))) = ⊤ := by
  have he := next_y_union_from_native_pivot2342 t h (ownerPrev2320 g)
  rwa [next_prev2320] at he

#print axioms own_prev_y_union_spans2320
end RectangularH3.G29OneTarget
