import FBV4DistinctPair1GroupSumV4_2039

/- Exact split of the timed-out GroupLiftV3 source. Source-only until independent verification. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

/-- The projected columns are EXACT sums of their actual physical
coefficients. The four semantic cases are all admitted original types. -/
theorem dp1GroupCorrRead2039 (point:DP1Var2039→ℂ) (h:DP1Corr2039)
    (g:DP1Group2039) (d:DP1D2039):
    qrGroupSum2039 dp1GroupQ2039 (dp1ActualC2039 point h) g d=dp1GroupCorrection2039 point h g d:=by
  classical
  rcases h with ⟨l,b⟩|⟨t,b⟩|⟨i,c,b⟩|⟨c,a⟩
  · change qrGroupSum2039 dp1GroupQ2039
      (smGroupCorr (fun q:DP1Label2039×DP1B2039=>q.1)
        (fun q d=>if d.2=q.2 then dp1XVal2039 point q.1 d.1 else 0) (l,b)) g d=_
    rw [dp1GroupQ2039,smGroupCorr_read]
    have groupEq:smGroupOf (fun u:DP1Nonleader2039=>u.1) l=dp1GroupOf2039 l:=by cases l <;> rfl
    rw [groupEq]
    by_cases hg:dp1GroupOf2039 l=g <;> by_cases hb:d.2=b <;> simp [dp1GroupCorrection2039,hg,hb]
  · rw [dp1GroupSumRead2039]
    by_cases h:d.1=0 ∧ d.2=b
    · simp only [dp1ActualC2039,dp1GroupCorrection2039,if_pos h,dp1XVal2039,dp1YVal2039,
        dp1GammaVal2039,dp1PolyGamma2039,Matrix.map_apply,map_add,map_sum,map_mul]
    · simp [dp1ActualC2039,dp1GroupCorrection2039,h]
  · rw [dp1GroupSumRead2039]
    by_cases h:d.1=dp1MarkLift2039 i ∧ d.2=b
    · simp only [dp1ActualC2039,dp1GroupCorrection2039,if_pos h,dp1XVal2039,dp1YVal2039,
        dp1MomentVal2039,dp1PolyMoment2039,map_add,map_sum,map_mul]
    · simp [dp1ActualC2039,dp1GroupCorrection2039,h]
  · rw [dp1GroupSumRead2039]
    by_cases h:d.1=a ∧ d.2=0
    · simp only [dp1ActualC2039,dp1GroupCorrection2039,if_pos h,dp1XVal2039,dp1YVal2039,
        dp1MomentVal2039,dp1PolyMoment2039,map_add,map_sum,map_mul]
    · simp [dp1ActualC2039,dp1GroupCorrection2039,h]

#print axioms dp1GroupCorrRead2039
end
end RectangularH3.FBOriginalV24
