import CoreFanQuotientContactRead428
import CoreFanRadialPlaneJet421

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

/-- Sharp tensor comparison in the original marked radial quotient.
The old and enlarged sections use the same outer kernel, and exact
pair/radial equations supply the enlarged-side normal readout. -/
theorem actual_chosen_contact_upper444 {a b c r : ℕ} {I P : Type*}
    [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    (m : Mark293 a b c r)
    (S Z : Submodule ℂ (ActualPairForms417 a b))
    (e : P →ₗ[ℂ] Z) (he : Function.Injective e)
    (A : Fin r → Submodule ℂ P) (C : Fin r → Submodule ℂ Z)
    (B : Fin r → Submodule ℂ (S.map (rawRadialSpan313 (literalMarkPack294 m)).mkQ))
    (hZ : ∀ g∈Z, dotProductEquiv ℂ (Fin a × Fin b) g∈S.dualAnnihilator)
    (hR : rawRadialSpan313 (literalMarkPack294 m)≤S)
    (Rad : Fin r → (PairArm300 a b → ℂ) → Prop)
    (hContact : ∀ i (y : B i), ∃ (η : PairArm300 a b → ℂ)
      (hy : literalPairMatrix362 m i *ᵥ η∈S), Rad i η ∧
        (⟨(rawRadialSpan313 (literalMarkPack294 m)).mkQ (literalPairMatrix362 m i *ᵥ η),
          Submodule.mem_map_of_mem hy⟩ : S.map (rawRadialSpan313 (literalMarkPack294 m)).mkQ)=y.val)
    (hArc : ∀ f : P →ₗ[ℂ] Module.Dual ℂ (S.map (rawRadialSpan313 (literalMarkPack294 m)).mkQ),
      (∀ i (p : A i) (y : B i), f (p:P) y.val=0) →
      ∃ (v : Mark293 a b c r) (N : Matrix I (Fin a × Fin b) (Polynomial ℂ)),
        ker (atParam N 0).mulVecLin=Z ∧
        (∀ z : Z, ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
          (atParam V 0).col ()=z.val ∧ N*V=0) ∧
        (∀ p : P, ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
          (atParam V 0).col ()=(e p).val ∧ N*V=0 ∧
          ∀ s : S, (pCoeff 1 V).col () ⬝ᵥ s.val=f p
            ⟨(rawRadialSpan313 (literalMarkPack294 m)).mkQ s.val,Submodule.mem_map_of_mem s.property⟩) ∧
        (∀ i (z : C i), ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
          (atParam V 0).col ()=(z:Z).val ∧ N*V=0 ∧
          movingPairPoly376 m v i*V=0 ∧ (movingRadials421 m v).transpose*V=0) ∧
        (∀ i, literalPairMatrix362 m i *ᵥ pairMotion362 v i∈S) ∧
        (∀ i (z : C i) (η : PairArm300 a b → ℂ), Rad i η → literalPairMatrix362 m i *ᵥ η∈S →
          (∃ y : B i, (rawRadialSpan313 (literalMarkPack294 m)).mkQ
            (literalPairMatrix362 m i *ᵥ η)=y.val.val) →
          (mixedHess374 (z:Z).val *ᵥ η) ⬝ᵥ pairMotion362 v i=0)) :
    finrank ℂ (labelledContactTensor403 C B)+finrank ℂ P*
      finrank ℂ (S.map (rawRadialSpan313 (literalMarkPack294 m)).mkQ) ≤
      finrank ℂ (labelledContactTensor403 A B)+finrank ℂ Z*
      finrank ℂ (S.map (rawRadialSpan313 (literalMarkPack294 m)).mkQ) := by
  let R := rawRadialSpan313 (literalMarkPack294 m)
  obtain ⟨read,hRead,hEval⟩ := quotient_contact_read428 R S
  apply contact_arc_upper407 Z e he A C B read
    (fun g hg => LinearMap.mem_ker.mpr (hRead g (hZ g hg)))
  intro f hf
  obtain ⟨v,N,hN,hExt,hOld,hLabel,hMove,hMix⟩ := hArc f hf
  refine ⟨N,hN,hExt,?_ ,?_⟩
  · intro p
    obtain ⟨V,hV,hK,hO⟩ := hOld p
    let u := (pCoeff 1 V).col ()
    have hRad (w : ActualPairForms417 a b) (hw : w∈R) : u ⬝ᵥ w=0 := by
      have h := hO ⟨w,hR hw⟩
      have hw0 : R.mkQ w=0 := LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
      have hz : (⟨R.mkQ w,Submodule.mem_map_of_mem (hR hw)⟩ : S.map R.mkQ)=0 :=
        Subtype.ext hw0
      exact h.trans (by rw [hz,map_zero])
    refine ⟨V,hV,hK,?_⟩
    apply LinearMap.ext
    rintro ⟨q,s,hs,rfl⟩
    exact (hEval u hRad ⟨s,hs⟩).trans (hO ⟨s,hs⟩)
  · intro i z
    obtain ⟨V,hV,hK,hP,hRV⟩ := hLabel i z
    have hRad := contact_radial_zero_jet421 m v V hRV (fun j => by
      rw [hV]
      exact ((Submodule.mem_dualAnnihilator _).mp (hZ (z:Z).val (z:Z).property)) _ (hMove j))
    refine ⟨V,hV,hK,?_⟩
    intro y
    obtain ⟨η,hy,hRadForm,hq⟩ := hContact i y
    have hv := contact_pair_zero_jet408 m v i V η hP (by
      rw [hV]
      exact hMix i z η hRadForm hy ⟨y,congrArg Subtype.val hq⟩)
    rw [← hq]
    exact (hEval _ hRad ⟨_,hy⟩).trans hv

#print axioms actual_chosen_contact_upper444
end
end RectangularH3.FortyEight.SmallWide
