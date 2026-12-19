import CoreFanContactArcUpper407
import CoreFanContactPairJet408

/-! The geometric labelled pair equation supplies the enlarged-side
premise of the sharp tensor comparison. No extra vanishing of the
labelled normal derivative is assumed. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

abbrev ActualPairForms417 (a b : ℕ) := Fin a × Fin b → ℂ

def actualContactRead417 {a b : ℕ} (S : Submodule ℂ (ActualPairForms417 a b)) :
    ActualPairForms417 a b →ₗ[ℂ] Module.Dual ℂ S :=
  S.subtype.dualMap.comp (dotProductEquiv ℂ (Fin a × Fin b)).toLinearMap

theorem actual_contact_upper417 {a b c r : ℕ} {I P : Type*}
    [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    (m : Mark293 a b c r) (S Z : Submodule ℂ (ActualPairForms417 a b))
    (e : P →ₗ[ℂ] Z) (he : Function.Injective e)
    (A : Fin r → Submodule ℂ P) (C : Fin r → Submodule ℂ Z) (B : Fin r → Submodule ℂ S)
    (hRead : Z≤ker (actualContactRead417 S))
    (hContact : ∀ (i : Fin r) (y : B i), ∃ η : PairArm300 a b → ℂ,
      literalPairMatrix362 m i *ᵥ η=(y:S).val)
    (hArc : ∀ f : P →ₗ[ℂ] Module.Dual ℂ S,
      (∀ i (x : A i) (y : B i), f (x:P) (y:S)=0) →
      ∃ (v : Mark293 a b c r) (N : Matrix I (Fin a × Fin b) (Polynomial ℂ)),
        ker (atParam N 0).mulVecLin=Z ∧
        (∀ z : Z, ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
          (atParam V 0).col ()=z.val ∧ N*V=0) ∧
        (∀ x : P, ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
          (atParam V 0).col ()=(e x).val ∧ N*V=0 ∧
            actualContactRead417 S ((pCoeff 1 V).col ())=f x) ∧
        (∀ i (z : C i), ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
          (atParam V 0).col ()=(z:Z).val ∧ N*V=0 ∧ movingPairPoly376 m v i*V=0) ∧
        (∀ i (z : C i) (y : B i) (η : PairArm300 a b → ℂ),
          literalPairMatrix362 m i *ᵥ η=(y:S).val →
          (mixedHess374 (z:Z).val *ᵥ η) ⬝ᵥ pairMotion362 v i=0)) :
    finrank ℂ (labelledContactTensor403 C B)+finrank ℂ P*finrank ℂ S ≤
      finrank ℂ (labelledContactTensor403 A B)+finrank ℂ Z*finrank ℂ S := by
  apply contact_arc_upper407 Z e he A C B (actualContactRead417 S) hRead
  intro f hf
  obtain ⟨v,N,hN,hExt,hOld,hPair,hMix⟩ := hArc f hf
  refine ⟨N,hN,hExt,hOld,?_⟩
  intro i z
  obtain ⟨V,hV,hKernel,hP⟩ := hPair i z
  refine ⟨V,hV,hKernel,?_⟩
  intro y
  obtain ⟨η,hη⟩ := hContact i y
  have hv := contact_pair_zero_jet408 m v i V η hP (by rw [hV]; exact hMix i z y η hη)
  change (pCoeff 1 V).col () ⬝ᵥ (y:S).val=0
  rwa [← hη]

#print axioms actual_contact_upper417
end
end RectangularH3.FortyEight.SmallWide
