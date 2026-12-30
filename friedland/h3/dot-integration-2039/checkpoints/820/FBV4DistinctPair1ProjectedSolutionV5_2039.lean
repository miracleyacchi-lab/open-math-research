import FBV4DistinctPair1FreeNormalV4_2039
import FBV4DistinctProjectedSolutionGeneric2039

/- Specialize only the genuine original physical entry formulas; no
normalization of a large fixed Fintype or matrix multiplication. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem dp1ProjectedSolution2039 (point:DP1Var2039→ℂ)
    (surj:Function.Surjective (dp1ProjectedMatrix2039 point).mulVec):
    ∀ S:Matrix DP1Group2039 DP1D2039 ℂ,∃Y:Matrix DP1Group2039 DP1Rad2039 ℂ,
      ∃l:DP1Corr2039→ℂ,Y*dp1RadMatrix2039+
        qrGroupSum2039 dp1GroupQ2039 (∑ h,l h•dp1ActualC2039 point h)=S:=by
  refine dp1ProjectedSolutionGeneric2039 dp1GroupQ2039 dp1RadMatrix2039
      (dp1ActualC2039 point) (dp1ProjectedMatrix2039 point) ?_ ?_ surj
  · intro g d j p
    rfl
  · intro g d h
    exact (dp1GroupCorrRead2039 point h g d).symm

#print axioms dp1ProjectedSolution2039
end
end RectangularH3.FBOriginalV24
