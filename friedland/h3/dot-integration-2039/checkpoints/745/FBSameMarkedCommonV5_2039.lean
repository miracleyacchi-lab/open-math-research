import FBSameMarkedAuxTargetV4_2039
import FBCommonPolynomialSurjV3

/- One common actual tuple, not a different auxiliary tuple for each
   group. The family contains the true nonbase free matrix and every
   actual per-group radial+tangent target. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
noncomputable section
variable {a n d:Nat}

def SMGateRows (a d:Nat):Unit⊕Fin d→Type
  | .inl _=>SMFree a
  | .inr _=>Fin a×Fin 4
def SMGateCols (a n d:Nat):Unit⊕Fin d→Type
  | .inl _=>SMFree a
  | .inr _=>SMRad n⊕SMCorr a n d
noncomputable def smGatePoly (L:SameMarkedLayout a n d):
    (j:Unit⊕Fin d)→Matrix (SMGateRows a d j) (SMGateCols a n d j) (SMPol a n d)
  | .inl _=>smAfreePoly L
  | .inr g=>smTargetPoly L g

theorem smCommonActual (L:SameMarkedLayout a n d):
    ∃z:SMVar a n d→ℂ,
      Function.Surjective ((smAfreePoly L).map (MvPolynomial.eval z)).mulVec ∧
      ∀g:Fin d,Function.Surjective ((smTargetPoly L g).map (MvPolynomial.eval z)).mulVec:=by
  classical
  let :∀j,Fintype (SMGateRows a d j):=fun j=>match j with
    | .inl _=>inferInstanceAs (Fintype (SMFree a))
    | .inr _=>inferInstanceAs (Fintype (Fin a×Fin 4))
  let :∀j,Fintype (SMGateCols a n d j):=fun j=>match j with
    | .inl _=>inferInstanceAs (Fintype (SMFree a))
    | .inr _=>inferInstanceAs (Fintype (SMRad n⊕SMCorr a n d))
  let :∀j,DecidableEq (SMGateRows a d j):=fun _=>Classical.decEq _
  have each:∀j:Unit⊕Fin d,∃z:SMVar a n d→ℂ,
      Function.Surjective ((smGatePoly L j).map (MvPolynomial.eval z)).mulVec:=by
    rintro (_|g)
    · exact ⟨smFreeEval L,smFreeSample_onto L⟩
    · exact ⟨smAuxEval L g,smAuxTarget_onto L g⟩
  obtain ⟨z,_,hall⟩:=common_polynomial_surjective (smGatePoly L) each 1 one_ne_zero
  exact ⟨z,hall (.inl ()),fun g=>hall (.inr g)⟩

#print axioms smCommonActual
end
end RectangularH3.FBOriginalV24
