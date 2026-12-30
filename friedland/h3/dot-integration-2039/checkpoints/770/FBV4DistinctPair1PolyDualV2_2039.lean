import FBV4DistinctPair1PolySourceV4_2039
import FBMarkedDistinctMatrixDuality2039

/- SOURCE ONLY. Literal conormal q6 equation matrix in the common actual
source α/θ-polynomial family. Row types are actual ordinary O equations and
private B/owner1-tail A moment equations; private weights are physical
products, not arbitrary projected entries. Auxiliary injectivity follows
from the exact slot proof. This supplies an actual transpose-surjectivity
witness to the prior common polynomial gate when accepted. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

abbrev DP1DualRow2039 := DP1Label2039⊕(DP1Color2039×DP1Slot2039)
abbrev DP1DualCol2039 := DP1Group2039×DP1QCoord2039

/-- Rows are actual O equations or selected actual PB/PT moments. -/
def dp1PolyL2039 (b : DP1B2039) : Matrix DP1DualRow2039 DP1DualCol2039 DP1Poly2039
  | .inl l, (g,j)=>if dp1GroupOf2039 l=g then dp1PolyX2039 l (dp1QAxis2039 b j) else 0
  | .inr (c,s), (g,j)=>if j=dp1SlotCoord2039 s then dp1PolyMoment2039 g (dp1SourceMomentAxis2039 s) c else 0

def dp1AuxL2039 (b : DP1B2039) (alpha : DP1Label2039→ℂ) : Matrix DP1DualRow2039 DP1DualCol2039 ℂ
  | .inl l, (g,j)=>if dp1GroupOf2039 l=g then dp1AuxX2039 b l (dp1QAxis2039 b j) else 0
  | .inr (c,s), (g,j)=>if j=dp1SlotCoord2039 s then dp1AuxGroupMoment2039 b alpha g (dp1SourceMomentAxis2039 s) c else 0

/-- Each entry is the same true source product evaluation. -/
theorem dp1PolyLAux2039 (b : DP1B2039) (alpha : DP1Label2039→ℂ) :
    (dp1PolyL2039 b).map (MvPolynomial.eval (dp1AuxPoint2039 b alpha))=dp1AuxL2039 b alpha := by
  classical
  ext i j
  rcases j with ⟨g,j⟩
  rcases i with l|⟨c,s⟩
  · by_cases h:dp1GroupOf2039 l=g
    · simp only [Matrix.map_apply,dp1PolyL2039,dp1AuxL2039,if_pos h,dp1PolyXAux2039]
    · simp only [Matrix.map_apply,dp1PolyL2039,dp1AuxL2039,if_neg h,map_zero]
  · by_cases h:j=dp1SlotCoord2039 s
    · simp only [Matrix.map_apply,dp1PolyL2039,dp1AuxL2039,if_pos h,dp1PolyMomentAux2039]
    · simp only [Matrix.map_apply,dp1PolyL2039,dp1AuxL2039,if_neg h,map_zero]

theorem dp1AuxLOrdRead2039 (b : DP1B2039) (alpha : DP1Label2039→ℂ) (z : DP1DualCol2039→ℂ) (l : DP1Label2039) :
    (dp1AuxL2039 b alpha).mulVec z (.inl l)=
      dp1RowDot2039 b (dp1AuxX2039 b l) (fun j=>z (dp1GroupOf2039 l,j)) := by
  classical
  simp only [Matrix.mulVec,dotProduct,dp1AuxL2039]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (dp1GroupOf2039 l)]
  · simp [dp1RowDot2039]
  · intro g _ ne
    simp [Ne.symm ne]
  · simp

theorem dp1AuxLMomentRead2039 (b : DP1B2039) (alpha : DP1Label2039→ℂ) (z : DP1DualCol2039→ℂ)
    (c : DP1Color2039) (s : DP1Slot2039) :
    (dp1AuxL2039 b alpha).mulVec z (.inr (c,s))=
      ∑ g:DP1Group2039,dp1AuxGroupMoment2039 b alpha g (dp1SourceMomentAxis2039 s) c *
        z (g,dp1SlotCoord2039 s) := by
  classical
  simp only [Matrix.mulVec,dotProduct,dp1AuxL2039]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_eq_single (dp1SlotCoord2039 s)]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

/-- Exact auxiliary injectivity from physical O and PB/PT equations.
No matrix entries evaluated numerically and no rank scan. -/
theorem dp1AuxLInjective2039 (b : DP1B2039) (alpha : DP1Label2039→ℂ) :
    Function.Injective (dp1AuxL2039 b alpha).mulVec := by
  classical
  intro x y eq
  let z:DP1DualCol2039→ℂ:=x-y
  have eqLin:(dp1AuxL2039 b alpha).mulVecLin x=(dp1AuxL2039 b alpha).mulVecLin y:=eq
  have hz:(dp1AuxL2039 b alpha).mulVec z=0:=by
    change (dp1AuxL2039 b alpha).mulVecLin (x-y)=0
    rw [map_sub,eqLin,sub_self]
  have zero:=dp1AuxPhysicalQ6Zero2039 b alpha (fun g j=>z (g,j))
    (fun l=>by
      have h:=congrFun hz (.inl l)
      rw [dp1AuxLOrdRead2039] at h
      exact h)
    (fun c s=>by
      have h:=congrFun hz (.inr (c,s))
      rw [dp1AuxLMomentRead2039] at h
      exact h)
  funext q
  rcases q with ⟨g,j⟩
  have h:=zero g j
  change x (g,j)-y (g,j)=0 at h
  exact sub_eq_zero.mp h

/-- Nonempty actual evaluation witness for each literal transpose L_b.
Feed this to the existing accepted common polynomial surjectivity lemma;
no arbitrary quotient matrix or duplicate common-open theorem. -/
theorem dp1PolyLTransposeWitness2039 (b : DP1B2039) :
    ∃ point : DP1Var2039→ℂ,
      Function.Surjective ((dp1PolyL2039 b).transpose.map (MvPolynomial.eval point)).mulVec := by
  let alpha : DP1Label2039→ℂ:=fun _=>0
  refine ⟨dp1AuxPoint2039 b alpha,?_⟩
  change Function.Surjective ((dp1PolyL2039 b).map (MvPolynomial.eval (dp1AuxPoint2039 b alpha))).transpose.mulVec
  rw [dp1PolyLAux2039]
  exact fbDistinctTransposeSurjOfInj2039 _ (dp1AuxLInjective2039 b alpha)

#print axioms dp1PolyLAux2039
#print axioms dp1AuxLOrdRead2039
#print axioms dp1AuxLMomentRead2039
#print axioms dp1AuxLInjective2039
#print axioms dp1PolyLTransposeWitness2039
end
end RectangularH3.FBOriginalV24
