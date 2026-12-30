import QRGroupedTargetLiftV3_2039
import QRGroupedTargetCommonV4_2039

/- Final generic distinct-block analytic interpolation interface:
   real actual source projected coordinate directions (proved by group
   reads) and one genuine target rank-one polynomial tuple, including
   its fixed mark. The correction family C is the original source
   family and independent of the receiver factor variables precisely
   in the DISTINCT-block case. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {K U G H A B:Type*} [Field K] [Infinite K]
variable [Fintype U] [Fintype G] [Fintype H] [Fintype A] [Fintype B]
variable [DecidableEq U] [DecidableEq G] [DecidableEq A] [DecidableEq B]
variable {q s:ℕ}

theorem qrTargetSpanEval2039 (fixed:Fin s↪A×B) (good:Finset (A×B))
    (x:qrTargetVars2039 q A B→K):
    (qrTargetSpanPoly2039 fixed good).map (eval x)=
      qrTargetSpanMatrix2039 ((qrTargetRadialPoly2039 fixed).map (eval x)) good := by
  ext d c
  rcases c with c|c
  · rfl
  · by_cases h:d=c.val <;> simp [qrTargetSpanPoly2039,qrTargetSpanMatrix2039,h]

theorem qrGroupCommonTargetAmbient2039
    (Q:Matrix G U K) (C:H→Matrix (U⊕G) (A×B) K)
    (fixed:Fin s↪A×B) (good:G→Finset (A×B))
    (cap:∀g,Nat.card {d:A×B // d∉good g ∧ d∉Set.range fixed}≤q)
    (unit:∀g (d:↥(good g)),qrGroupUnit2039 (K:=K) g d.val∈
      LinearMap.range (qrGroupCorrLin2039 Q C)):
    ∃ x:qrTargetVars2039 q A B→K,Function.Surjective
      (augmentMatrix (qrGroupFree2039 Q)
        ((qrTargetRadialPoly2039 fixed).map (eval x)) C).mulVec := by
  classical
  obtain ⟨x,hx⟩:=qrAllGroupTargetSpan2039 (K:=K) fixed good cap
  refine ⟨x,qrGroupTargetAmbient2039 Q _ C good ?_ unit⟩
  intro g
  rw [←qrTargetSpanEval2039 fixed (good g) x]
  exact hx g

#print axioms qrTargetSpanEval2039
#print axioms qrGroupCommonTargetAmbient2039
end
end RectangularH3.FBOriginalV24
