import CoreFanUpperOldJet440
import CoreFanChosenQuotientUpper444

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

/-- Assemble the sharp radial-quotient bound directly using the old
conormal numerator columns. The readout of old-support sections is no
longer a premise; it follows from the prescribed physical velocity. -/
theorem actual_chosen_upper_from_columns445
    {a b c r : ℕ} {I : Type*}
    (m : Mark293 a b c r) (S Z : Submodule ℂ (ActualPairForms417 a b))
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (inc : range T.mulVecLin →ₗ[ℂ] Z) (hi : Function.Injective inc)
    (hInc : ∀ p, (inc p).val=p.val)
    (A : Fin r → Submodule ℂ (range T.mulVecLin))
    (C : Fin r → Submodule ℂ Z)
    (B : Fin r → Submodule ℂ (S.map (rawRadialSpan313 (literalMarkPack294 m)).mkQ))
    (hZ : ∀ g∈Z, dotProductEquiv ℂ (Fin a × Fin b) g∈S.dualAnnihilator)
    (hR : rawRadialSpan313 (literalMarkPack294 m)≤S)
    (Rad : Fin r → (PairArm300 a b → ℂ) → Prop)
    (hContact : ∀ i (y : B i), ∃ (η : PairArm300 a b → ℂ)
      (hy : literalPairMatrix362 m i *ᵥ η∈S), Rad i η ∧
        (⟨(rawRadialSpan313 (literalMarkPack294 m)).mkQ (literalPairMatrix362 m i *ᵥ η),
          Submodule.mem_map_of_mem hy⟩ : S.map (rawRadialSpan313 (literalMarkPack294 m)).mkQ)=y.val)
    (hArc : ∀ f : range T.mulVecLin →ₗ[ℂ]
          Module.Dual ℂ (S.map (rawRadialSpan313 (literalMarkPack294 m)).mkQ),
      (∀ i (p : A i) (y : B i), f (p:range T.mulVecLin) y.val=0) →
      ∃ (v : Mark293 a b c r) (M : Matrix I (Fin a × Fin b) (Polynomial ℂ))
        (N : Matrix (Fin a × Fin b) (Fin c) (Polynomial ℂ))
        (D : Matrix (Fin a × Fin b) (Fin c) ℂ) (δ : ℂ),
        ker (atParam M 0).mulVecLin=Z ∧ M*N=0 ∧ atParam N 0=T ∧ pCoeff 1 N=δ • T+D ∧
        (∀ u (s : S), (D *ᵥ u) ⬝ᵥ s.val=f (T.mulVecLin.rangeRestrict u)
          ⟨(rawRadialSpan313 (literalMarkPack294 m)).mkQ s.val,Submodule.mem_map_of_mem s.property⟩) ∧
        (∀ z : Z, ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
          (atParam V 0).col ()=z.val ∧ M*V=0) ∧
        (∀ i (z : C i), ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
          (atParam V 0).col ()=(z:Z).val ∧ M*V=0 ∧
          movingPairPoly376 m v i*V=0 ∧ (movingRadials421 m v).transpose*V=0) ∧
        (∀ i, literalPairMatrix362 m i *ᵥ pairMotion362 v i∈S) ∧
        (∀ i (z : C i) (η : PairArm300 a b → ℂ), Rad i η → literalPairMatrix362 m i *ᵥ η∈S →
          (∃ y : B i, (rawRadialSpan313 (literalMarkPack294 m)).mkQ
            (literalPairMatrix362 m i *ᵥ η)=y.val.val) →
          (mixedHess374 (z:Z).val *ᵥ η) ⬝ᵥ pairMotion362 v i=0)) :
    finrank ℂ (labelledContactTensor403 C B)+finrank ℂ (range T.mulVecLin)*
      finrank ℂ (S.map (rawRadialSpan313 (literalMarkPack294 m)).mkQ) ≤
      finrank ℂ (labelledContactTensor403 A B)+finrank ℂ Z*
      finrank ℂ (S.map (rawRadialSpan313 (literalMarkPack294 m)).mkQ) := by
  apply actual_chosen_contact_upper444 m S Z inc hi A C B hZ hR Rad hContact
  intro f hf
  obtain ⟨v,M,N,D,δ,hM,hN,h0,h1,hD,hExt,hS,hV,hMix⟩ := hArc f hf
  refine ⟨v,M,hM,hExt,?_ ,hS,hV,hMix⟩
  intro p
  have hInit (q : range T.mulVecLin) (w : S) : q.val ⬝ᵥ w.val=0 := by
    have hz : q.val∈Z := hInc q ▸ (inc q).property
    exact ((Submodule.mem_dualAnnihilator _).mp (hZ q.val hz)) _ w.property
  obtain ⟨V,hV0,hVM,hVF⟩ := actual_old_quotient_jet440
    (rawRadialSpan313 (literalMarkPack294 m)) S T D f M N δ hN h0 h1 hInit hD p
  exact ⟨V,hV0.trans (hInc p).symm,hVM,hVF⟩

#print axioms actual_chosen_upper_from_columns445
end
end RectangularH3.FortyEight.SmallWide
