import FBV4DistinctPair1FreeNormalV4_2039

/- Exact split of the timed-out GroupLiftV3 source. Source-only until independent verification. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

/-- Exact group-projected span solves arbitrary matrix right side using
the true radial independent coefficients and actual shared velocities.
This is the hypothesis of the already accepted QR lifting theorem. -/
theorem dp1ProjectedSolution2039 (point:DP1Var2039→ℂ)
    (surj:Function.Surjective (dp1ProjectedMatrix2039 point).mulVec):
    ∀ S:Matrix DP1Group2039 DP1D2039 ℂ,∃Y:Matrix DP1Group2039 DP1Rad2039 ℂ,
      ∃l:DP1Corr2039→ℂ,Y*dp1RadMatrix2039+
        qrGroupSum2039 dp1GroupQ2039 (∑ h,l h•dp1ActualC2039 point h)=S:=by
  classical
  intro S
  obtain ⟨v,hv⟩:=surj (fun q=>S q.1 q.2)
  let Y:Matrix DP1Group2039 DP1Rad2039 ℂ:=fun g q=>v (.inl (g,q))
  let l:DP1Corr2039→ℂ:=fun h=>v (.inr h)
  refine ⟨Y,l,?_⟩
  ext g d
  have eq:=congrFun hv (g,d)
  change (∑ q:DP1ProjCol2039,dp1ProjectedMatrix2039 point (g,d) q*v q)=S g d at eq
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at eq
  change (∑ g':DP1Group2039,∑ q:DP1Rad2039,
    (if g=g' then dp1RadMatrix2039 q d else 0)*v (.inl (g',q)))+
      (∑ h:DP1Corr2039,dp1GroupCorrection2039 point h g d*v (.inr h))=S g d at eq
  rw [Finset.sum_eq_single g] at eq
  · change (∑ q:DP1Rad2039,Y g q*dp1RadMatrix2039 q d)+
      qrGroupSum2039 dp1GroupQ2039 (∑ h,l h•dp1ActualC2039 point h) g d=S g d
    rw [smGroupSum_coeff]
    simp only [dp1GroupCorrRead2039,Y,l]
    simpa [mul_comm] using eq
  · intro j _ ne
    simp [Ne.symm ne]
  · simp

#print axioms dp1ProjectedSolution2039
end
end RectangularH3.FBOriginalV24
