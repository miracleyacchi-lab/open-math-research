import FBV4DistinctPair1ProjectedSolutionV5_2039

/- Exact split of the timed-out GroupLiftV3 source. Source-only until independent verification. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

/-- Complete actual source-row interpolation in semantic coordinate labels.
The only remaining step to original V4LocalWitness is honest finite
bijections / exact original-template row reads. -/
theorem dp1SemanticAmbient2039 :
    ∃ point:DP1Var2039→ℂ,Function.Surjective
      (augmentMatrix (dp1FullFreeActual2039 point) dp1RadMatrix2039 (dp1ActualC2039 point)).mulVec:=by
  obtain ⟨point,_hq,free,gamma,L⟩:=dp1CommonRank2039 1 one_ne_zero
  have onto:=dp1ProjectedSurj2039 point gamma L
  refine ⟨point,?_⟩
  rw [dp1FreeActualNormal2039]
  apply sm_augment_free_right _ _ _ _ (dp1TopFreeActualOnto2039 point free)
  exact qrGroupAmbientSurj2039 _ _ _ (dp1ProjectedSolution2039 point onto)

#print axioms dp1SemanticAmbient2039
end
end RectangularH3.FBOriginalV24
