import X2ShortRetained0245
import X2OwnerWave0453
import X2NativeKernelFrame0203
import X2LiteralLeadOntoAllBranches0330

namespace RectangularH3.X2
open scoped BigOperators
open Module Submodule LinearMap TensorProduct

/-- Only the actual fields needed by original raw slot admission.
Unlike the old short record neither donor velocity is identified with
its slope list. Both donors are actual functions of the same Pg/frames. -/
structure LongMarkedPhysical1550
    (p u e p' u' e' ell K d r d' r' m nNext nOut : ℕ)
    {H : Type} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (Ui Ug : Submodule ℂ H) (Pg : H→ₗ[ℂ](Fin K→ℂ)) (starJ : Fin e') where
  Di : LiteralDonor0134 ℂ (Fin p) (Fin u⊕Fin e) (Fin K) (Fin ell)
  Dj : LiteralDonor0134 ℂ (Fin p') (Fin u'⊕Fin e') (Fin K) (Fin ell)
  w : (Fin (d-r)⊕Fin r)→Fin p→ℂ
  v : (Fin (d'-r')⊕Fin r')→Fin p'→ℂ
  s0 : ℂ
  s1 : ℂ
  a0 : ℂ
  Fi : (Fin p⊕(Fin u⊕Fin e)→ℂ)≃ₗ[ℂ] Ui
  Fj : (Fin p'⊕(Fin u'⊕Fin e')→ℂ)→ₗ[ℂ]H
  Next : Submodule ℂ H
  Out : Submodule ℂ H
  hSi : Function.Injective Di.slope
  hNZi : ∀ h,Di.slope h≠s0
  hStar : ∀ t : Fin e,Di.slope (.inr (.inr t))=s1
  hSj : Function.Injective Dj.slope
  hNZj : ∀ h,Dj.slope h≠a0
  hJjI : Function.Injective Fj
  hYj : Function.Surjective (Pg.comp Fj)
  hNextDim : finrank ℂ Next=nNext
  hOutDim : finrank ℂ Out=nOut
  hUiNext : Ui⊔Next=⊤
  hOutUi : Out⊔Ui=⊤
  hOutUg : Out⊔Ug=⊤
  hJjUi : Fj.range⊔Ui=⊤
  hJjUg : Fj.range⊔Ug=⊤
  hWi : finrank ℂ (span ℂ (Set.range (nativeBasicLift0203 (K:=ℂ) (B:=Fin p) (E:=Fin u⊕Fin e) ∘ w)))=d
  hN : finrank ℂ (LinearMap.ker (Out.mkQ.comp (Ui.subtype.comp Fi.toLinearMap)))=m
  hSN : (span ℂ (Set.range (nativeBasicLift0203 (K:=ℂ) (B:=Fin p) (E:=Fin u⊕Fin e) ∘
      w ∘ (Sum.inl : Fin (d-r)→Fin (d-r)⊕Fin r)))).map (coordinateDiagonal (slopeDiagonal0113 Di.slope s1))≤
      LinearMap.ker (Out.mkQ.comp (Ui.subtype.comp Fi.toLinearMap))
  hNW : Disjoint (LinearMap.ker (Out.mkQ.comp (Ui.subtype.comp Fi.toLinearMap)))
    (span ℂ (Set.range (nativeBasicLift0203 (K:=ℂ) (B:=Fin p) (E:=Fin u⊕Fin e) ∘ w)))
  hNextKer : (Next.mkQ.comp (Ui.subtype.comp Fi.toLinearMap)).ker=
    span ℂ (Set.range (nativeBasicLift0203 (K:=ℂ) (B:=Fin p) (E:=Fin u⊕Fin e) ∘ w))
  hYi : Di.y=(Pg.comp (Ui.subtype.comp Fi.toLinearMap)) ∘ literalCoordinate0330
  hDy : Dj.y=(Pg.comp Fj) ∘ ownerCoordinate0453
  hV : LinearIndependent ℂ v
  hJNext : (Ui.mkQ.comp Fj).ker=span ℂ (Set.range (nativeBasicLift0203 (K:=ℂ) (B:=Fin p') (E:=Fin u'⊕Fin e') ∘ v))
  hJW : Disjoint (Pg.comp Fj).ker (span ℂ (Set.range (nativeBasicLift0203 (K:=ℂ) (B:=Fin p') (E:=Fin u'⊕Fin e') ∘ v)))
  hJS : span ℂ (Set.range ((ownerWave0453 (Q:=Fin u') (S:=Fin e') (fun l=>Dj.slope (.inl l))
      (Dj.slope (.inr (.inr starJ))) ∘ v) ∘ (Sum.inl : Fin (d'-r')→Fin (d'-r')⊕Fin r')))≤(Pg.comp Fj).ker
  hBasic : finrank ℂ ((nativeBasicLift0203 (K:=ℂ) (B:=Fin p') (E:=Fin u'⊕Fin e')).range.map (Pg.comp Fj)) =
    min K (p'-(d'-r'))
  hH0 : finrank ℂ (span ℂ (Set.range (literalCoreColumn0134 Di Dj w (w ∘ Sum.inl)
      a0 v (v ∘ Sum.inr)))) =
    Fintype.card (PrimaryMark0134 (Fin p) (Fin e) (Fin (d-r)⊕Fin r) (Fin (d-r)))+
    Fintype.card (SecondaryMark0134 (Fin u') (Fin e') (Fin (d'-r')⊕Fin r') (Fin r'))

#print axioms LongMarkedPhysical1550
end RectangularH3.X2
