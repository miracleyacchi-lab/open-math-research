import LinearRado139
import OddBoundaryActualReps137
import OddBoundaryLastEvaluation137

/-! Exact BOUNDARY handoff from Hall inequalities of the projected
attainable evaluations to their simultaneous selection and the final
injective evaluation. Actual evaluations, not arbitrary vectors of
their linear spans, are selected in the final result. -/
namespace RectangularH3.OddBoundary139

open Module Submodule
open scoped BigOperators

/-- All finite subset ranks are computed in the actual common quotient.
This selects one real attainable vector from each prescribed set. -/
theorem choose_projected_actual {V I : Type*} [Fintype I]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Submodule ℂ V) (A : I→Set V)
    (hall : ∀ T : Finset I, T.card ≤ finrank ℂ
      (joint (fun i => span ℂ (H.mkQ '' A i)) T)) :
    ∃ r : I→V, (∀ i, r i∈A i) ∧ LinearIndependent ℂ (fun i => H.mkQ (r i)) := by
  classical
  let U i := span ℂ (H.mkQ '' A i)
  obtain ⟨x,hx,xU⟩ := exists_independent_subspace_representatives U Finset.univ
    (fun T _ => hall T)
  have hx' : LinearIndependent ℂ x := by
    rwa [Finset.coe_univ,linearIndepOn_univ_iff] at hx
  obtain ⟨z,hz,zA⟩ := RectangularH3.OddBoundary137.choose_actual_representatives hx'
    (fun i => xU i (Finset.mem_univ i))
  choose r rr hz' using zA
  refine ⟨r,rr,?_⟩
  have he : (fun i => H.mkQ (r i))=z := funext hz'
  rw [he]
  exact hz

/-- The final BOUNDARY evaluation has one mark per independent chosen
actual line and the 3D evaluation. Its kernel is trivial. -/
theorem last_evaluation_from_hall {V W I : Type*} [Fintype I]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (e : W →ₗ[ℂ] V) (he : Function.Injective e) (A : I→Set V)
    (hall : ∀ T : Finset I, T.card ≤ finrank ℂ
      (joint (fun i => span ℂ (e.range.mkQ '' A i)) T)) :
    ∃ r : I→V, (∀ i, r i∈A i) ∧
      ∀ (w : W) (f : I→ℂ), e w + ∑ i, f i • r i =0 → w=0 ∧ ∀ i, f i=0 := by
  obtain ⟨r,hr,hrind⟩ := choose_projected_actual e.range A hall
  exact ⟨r,hr,fun _ _ h => RectangularH3.OddBoundary137.last_evaluation_zero e he r hrind h⟩

#print axioms choose_projected_actual
#print axioms last_evaluation_from_hall
end RectangularH3.OddBoundary139
