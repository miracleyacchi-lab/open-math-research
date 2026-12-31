import FBV4DistinctPair9ProjectedCompoundV2_2039
import FBV4DistinctProjectedSolutionGeneric2039

/- Exact split of the timed-out GroupLiftV3 source. Source-only until independent verification. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

/-- Coordinate bijection of the real 63 physical free columns. -/
theorem dp9RankIndexOnto2039 : ∀ v:DP9Free2039,∃u:DP9Nonleader2039,dp9RankIndex2039 u=v:=by
  have inj : Function.Injective dp9RankIndex2039 := fun _ _ h => dp9RankIndexUnique2039 _ _ h
  have cards : Fintype.card DP9Nonleader2039 = Fintype.card DP9Free2039 := by
    rw [dp9NonleaderCard2039]
    change 63 = Fintype.card (Fin 21 × Fin 3)
    simp [Fintype.card_prod]
  exact ((Fintype.bijective_iff_injective_and_card dp9RankIndex2039).mpr ⟨inj,cards⟩).2
noncomputable def dp9RankEquiv2039 : DP9Nonleader2039≃DP9Free2039 :=
  Equiv.ofBijective dp9RankIndex2039 ⟨dp9RankIndexUnique2039,dp9RankIndexOnto2039⟩

def dp9FullFreeActual2039 (point:DP9Var2039→ℂ) : Matrix DP9Label2039 DP9Nonleader2039 ℂ :=
  fun l u=>MvPolynomial.eval point (dp9PolyAFull2039 l (dp9RankEquiv2039 u))
def dp9TopFreeActual2039 (point:DP9Var2039→ℂ) : Matrix DP9Nonleader2039 DP9Nonleader2039 ℂ :=
  fun l u=>dp9FullFreeActual2039 point (.inl l) u

theorem dp9TopFreeActualOnto2039 (point:DP9Var2039→ℂ)
    (surj:Function.Surjective (dp9PolyAFree2039.map (MvPolynomial.eval point)).mulVec):
    Function.Surjective (dp9TopFreeActual2039 point).mulVec:=by
  intro y
  obtain ⟨x,hx⟩:=surj y
  refine ⟨fun u=>x (dp9RankEquiv2039 u),?_⟩
  funext l
  have h:=congrFun hx l
  change (∑ u:DP9Nonleader2039,MvPolynomial.eval point (dp9PolyAFree2039 l (dp9RankEquiv2039 u))*
      x (dp9RankEquiv2039 u))=y l
  rw [Equiv.sum_comp (dp9RankEquiv2039) (fun v=>MvPolynomial.eval point (dp9PolyAFree2039 l v)*x v)]
  exact h

#print axioms dp9RankIndexOnto2039
#print axioms dp9TopFreeActualOnto2039
end
end RectangularH3.FBOriginalV24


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
theorem dp9FreeActualNormal2039 (point:DP9Var2039→ℂ):
    dp9FullFreeActual2039 point=qrGroupFree2039 dp9GroupQ2039*dp9TopFreeActual2039 point:=by
  classical
  ext l u
  rcases l with v|g
  · change dp9TopFreeActual2039 point v u=
      ∑ q:DP9Nonleader2039,(if v=q then 1 else 0)*dp9TopFreeActual2039 point q u
    rw [Finset.sum_eq_single v]
    · simp
    · intro q _ ne
      simp [Ne.symm ne]
    · simp
  · have h:=congrArg (MvPolynomial.eval point) (dp9PolyAGroupZero2039 g (dp9RankEquiv2039 u))
    simp only [map_add,map_sum,map_zero] at h
    have left:dp9FullFreeActual2039 point (.inr g) u=
        -(∑ s:DP9Unused2039 g,dp9TopFreeActual2039 point ⟨g,s⟩ u):=by
      change MvPolynomial.eval point (dp9PolyAFull2039 (.inr g) (dp9RankEquiv2039 u))=
        -(∑ s:DP9Unused2039 g,MvPolynomial.eval point (dp9PolyAFull2039 (.inl ⟨g,s⟩) (dp9RankEquiv2039 u)))
      linear_combination h
    rw [left]
    simp only [Matrix.mul_apply,qrGroupFree2039,dp9GroupQ2039,smGroupQ]
    rw [Fintype.sum_sigma,Finset.sum_eq_single g]
    · simp [←Finset.sum_neg_distrib]
    · intro j _ ne
      simp [ne]
    · simp

#print axioms dp9FreeActualNormal2039
end
end RectangularH3.FBOriginalV24


/- Specialize only the genuine original physical entry formulas; no
normalization of a large fixed Fintype or matrix multiplication. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem dp9ProjectedSolution2039 (point:DP9Var2039→ℂ)
    (surj:Function.Surjective (dp9ProjectedMatrix2039 point).mulVec):
    ∀ S:Matrix DP9Group2039 DP9D2039 ℂ,∃Y:Matrix DP9Group2039 DP9Rad2039 ℂ,
      ∃l:DP9Corr2039→ℂ,Y*dp9RadMatrix2039+
        qrGroupSum2039 dp9GroupQ2039 (∑ h,l h•dp9ActualC2039 point h)=S:=by
  refine dp1ProjectedSolutionGeneric2039 dp9GroupQ2039 dp9RadMatrix2039
      (dp9ActualC2039 point) (dp9ProjectedMatrix2039 point) ?_ ?_ surj
  · intro g d j p
    rfl
  · intro g d h
    exact (dp9GroupCorrRead2039 point h g d).symm

#print axioms dp9ProjectedSolution2039
end
end RectangularH3.FBOriginalV24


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
theorem dp9SemanticAmbient2039 :
    ∃ point:DP9Var2039→ℂ,Function.Surjective
      (augmentMatrix (dp9FullFreeActual2039 point) dp9RadMatrix2039 (dp9ActualC2039 point)).mulVec:=by
  obtain ⟨point,_hq,free,gamma,L⟩:=dp9CommonRank2039 1 one_ne_zero
  have onto:=dp9ProjectedSurj2039 point gamma L
  refine ⟨point,?_⟩
  rw [dp9FreeActualNormal2039]
  apply sm_augment_free_right _ _ _ _ (dp9TopFreeActualOnto2039 point free)
  exact qrGroupAmbientSurj2039 _ _ _ (dp9ProjectedSolution2039 point onto)

#print axioms dp9SemanticAmbient2039
end
end RectangularH3.FBOriginalV24
