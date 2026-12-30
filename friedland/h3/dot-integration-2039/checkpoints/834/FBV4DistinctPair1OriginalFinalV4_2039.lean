import FBV4DistinctPair1OriginalCorrV4_2039

namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

/-- Exact original local pair1 (mathematical source-only pending checks).
No artificial witness type or numeric substitute for V4LocalWitness. -/
theorem v4_local_pair1_distinct_structural2039 : V4LocalWitness 1:=by
  obtain ⟨point,onto⟩:=dp1SemanticAmbient2039
  let D:=dp1OrigFactors2039 point
  have sem:=augmentMatrix_formula_of_surjective (dp1FullFreeActual2039 point)
    dp1RadMatrix2039 (dp1ActualC2039 point) onto
  refine ⟨D,?_⟩
  apply v4_actual_subfamily_into_full
    dp1OrigSrcEquiv2039.symm dp1OrigD2039.symm dp1OrigFreeEquiv2039.symm
    dp1OrigRadEquiv2039.symm dp1OrigCorrLabel2039
    (v4localA 1 D) (v4localB 1 D) (v4localCorr 1 D)
    (dp1FullFreeActual2039 point) dp1RadMatrix2039 (dp1ActualC2039 point)
  · intro i j
    have read:=congrFun (congrFun (dp1OrigFreeRead2039 point)
      (dp1OrigSrcEquiv2039.symm i)) (dp1OrigFreeEquiv2039.symm j)
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using read
  · intro i j
    have read:=congrFun (congrFun (dp1OrigRadRead2039 point)
      (dp1OrigRadEquiv2039.symm i)) (dp1OrigD2039.symm j)
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using read
  · intro h i j
    have read:=congrFun (congrFun (dp1OrigCorrRead2039 point h)
      (dp1OrigSrcEquiv2039.symm i)) (dp1OrigD2039.symm j)
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using read
  · exact sem


#print axioms v4_local_pair1_distinct_structural2039
end
end RectangularH3.FBOriginalV24
