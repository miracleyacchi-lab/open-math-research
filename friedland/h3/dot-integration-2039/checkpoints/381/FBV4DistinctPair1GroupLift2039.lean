import FBV4DistinctPair1ProjectedMatrix2039
import FBSameMarkedGroupAlgebraV2_2039
import FBAugmentedReindex

/- SOURCE ONLY. Projected → full source row lift for DISTINCT pair1 using
the existing QR group elimination and floor's shared actual right-free
normalization. All matrices use genuine X/Y physical scalar products
and original physical f_j receiving basis, not the dual g basis. -/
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

/-- Coordinate bijection of the real 57 physical free columns. -/
theorem dp1RankIndexOnto2039 : ∀ v:DP1Free2039,∃u:DP1Nonleader2039,dp1RankIndex2039 u=v:=by
  decide +kernel
noncomputable def dp1RankEquiv2039 : DP1Nonleader2039≃DP1Free2039 :=
  Equiv.ofBijective dp1RankIndex2039 ⟨dp1RankIndexUnique2039,dp1RankIndexOnto2039⟩

def dp1FullFreeActual2039 (point:DP1Var2039→ℂ) : Matrix DP1Label2039 DP1Nonleader2039 ℂ :=
  fun l u=>MvPolynomial.eval point (dp1PolyAFull2039 l (dp1RankEquiv2039 u))
def dp1TopFreeActual2039 (point:DP1Var2039→ℂ) : Matrix DP1Nonleader2039 DP1Nonleader2039 ℂ :=
  fun l u=>dp1FullFreeActual2039 point (.inl l) u

theorem dp1TopFreeActualOnto2039 (point:DP1Var2039→ℂ)
    (surj:Function.Surjective (dp1PolyAFree2039.map (MvPolynomial.eval point)).mulVec):
    Function.Surjective (dp1TopFreeActual2039 point).mulVec:=by
  intro y
  obtain ⟨x,hx⟩:=surj y
  refine ⟨fun u=>x (dp1RankEquiv2039 u),?_⟩
  funext l
  have h:=congrFun hx l
  change (∑ u:DP1Nonleader2039,MvPolynomial.eval point (dp1PolyAFree2039 l (dp1RankEquiv2039 u))*
      x (dp1RankEquiv2039 u))=y l
  rw [Equiv.sum_comp (dp1RankEquiv2039) (fun v=>MvPolynomial.eval point (dp1PolyAFree2039 l v)*x v)]
  exact h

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

#print axioms dp1GroupSumRead2039
#print axioms dp1GroupCorrRead2039
#print axioms dp1RankIndexOnto2039
#print axioms dp1TopFreeActualOnto2039
#print axioms dp1FreeActualNormal2039
#print axioms dp1ProjectedSolution2039
#print axioms dp1SemanticAmbient2039
end
end RectangularH3.FBOriginalV24
