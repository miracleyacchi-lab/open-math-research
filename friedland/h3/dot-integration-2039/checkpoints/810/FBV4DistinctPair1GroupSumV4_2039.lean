import FBV4DistinctPair1ProjectedMatrixV3_2039
import FBSameMarkedGroupAlgebraV3_2039

/- Exact split of the timed-out GroupLiftV3 source. Source-only until independent verification. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

def dp1GroupQ2039 : Matrix DP1Group2039 DP1Nonleader2039 ℂ :=
  smGroupQ (fun u:DP1Nonleader2039=>u.1)

/-- Exact projected sum over true labels of one group. -/
theorem dp1GroupSumRead2039 (T:Matrix DP1Label2039 DP1D2039 ℂ)
    (g:DP1Group2039) (d:DP1D2039):
    qrGroupSum2039 dp1GroupQ2039 T g d=
      (∑ s:DP1Unused2039 g,T (.inl ⟨g,s⟩) d)+T (.inr g) d:=by
  classical
  simp only [qrGroupSum2039,dp1GroupQ2039,smGroupQ]
  rw [Fintype.sum_sigma,Finset.sum_eq_single g]
  · simp [add_comm]
  · intro h _ ne
    simp [ne]
  · simp

def dp1ActualC2039 (point:DP1Var2039→ℂ) (h:DP1Corr2039) : Matrix DP1Label2039 DP1D2039 ℂ :=
  fun l d=>match h with
  | .inl (l',b)=>if l=l' then (if d.2=b then dp1XVal2039 point l' d.1 else 0) else 0
  | .inr (.inl (t,b))=>if d.1=0 ∧ d.2=b then
      dp1XVal2039 point l (dp1TailLift2039 t)*dp1YVal2039 point l 0 else 0
  | .inr (.inr (.inl (i,c,b)))=>if d.1=dp1MarkLift2039 i ∧ d.2=b then
      dp1XVal2039 point l (dp1MarkLift2039 i)*dp1YVal2039 point l (dp1OrdLift2039 c) else 0
  | .inr (.inr (.inr (c,a)))=>if d.1=a ∧ d.2=0 then
      dp1XVal2039 point l 1*dp1YVal2039 point l (dp1OrdLift2039 c) else 0

#print axioms dp1GroupSumRead2039
end
end RectangularH3.FBOriginalV24
