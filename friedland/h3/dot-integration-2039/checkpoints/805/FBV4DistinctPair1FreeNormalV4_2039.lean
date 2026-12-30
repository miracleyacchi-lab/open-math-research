import FBV4DistinctPair1FreeCoordV4_2039

/- Exact split of the timed-out GroupLiftV3 source. Source-only until independent verification. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

/-- Actual tail-sum-zero, and only that, determines the original leader
rows of the free matrix. Exact right change of coordinates. -/
theorem dp1FreeActualNormal2039 (point:DP1Var2039→ℂ):
    dp1FullFreeActual2039 point=qrGroupFree2039 dp1GroupQ2039*dp1TopFreeActual2039 point:=by
  classical
  ext l u
  rcases l with v|g
  · change dp1TopFreeActual2039 point v u=
      ∑ q:DP1Nonleader2039,(if v=q then 1 else 0)*dp1TopFreeActual2039 point q u
    rw [Finset.sum_eq_single v]
    · simp
    · intro q _ ne
      simp [Ne.symm ne]
    · simp
  · have h:=congrArg (MvPolynomial.eval point) (dp1PolyAGroupZero2039 g (dp1RankEquiv2039 u))
    simp only [map_add,map_sum,map_zero] at h
    have left:dp1FullFreeActual2039 point (.inr g) u=
        -(∑ s:DP1Unused2039 g,dp1TopFreeActual2039 point ⟨g,s⟩ u):=by
      change MvPolynomial.eval point (dp1PolyAFull2039 (.inr g) (dp1RankEquiv2039 u))=
        -(∑ s:DP1Unused2039 g,MvPolynomial.eval point (dp1PolyAFull2039 (.inl ⟨g,s⟩) (dp1RankEquiv2039 u)))
      linear_combination h
    rw [left]
    simp only [Matrix.mul_apply,qrGroupFree2039,dp1GroupQ2039,smGroupQ]
    rw [Fintype.sum_sigma,Finset.sum_eq_single g]
    · simp [←Finset.sum_neg_distrib]
    · intro j _ ne
      simp [ne]
    · simp

#print axioms dp1FreeActualNormal2039
end
end RectangularH3.FBOriginalV24
