import CoreFanCanonicalQuotientSection592

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Polynomial
noncomputable section

theorem shared_section_quotient_jet616 {I J V D Y : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    [AddCommGroup Y] [Module ℂ Y]
    (F : Matrix I J ℂ[X]) (X : Matrix V J ℂ) (N : Matrix V Unit ℂ[X])
    (e : ℂ[X]) (he : e.eval 0≠0)
    (hF : ∀ t, e.eval t≠0 → (atParam F t).rank≤(atParam F 0).rank)
    (hN : ∀ t, e.eval t≠0 → dotProductEquiv ℂ V ((atParam N t).col ()) ∈
      ((ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator)
    (M : (V → ℂ) →ₗ[ℂ] Y) (hM : Function.Surjective M)
    (hRad : ∀ t, e.eval t≠0 → ker M ≤ (ker (atParam F t).mulVecLin).map X.mulVecLin)
    (s : ℂ) (dF : Matrix I J ℂ)
    (hF1 : pCoeff 1 F=s • atParam F 0+dF)
    (l : Module.Dual ℂ (I → ℂ))
    (hl : ∀ v, l (atParam F 0 *ᵥ v)=
      dotProductEquiv ℂ V ((atParam N 0).col ()) (X *ᵥ v)) :
    ∃ (L : ℂ → Module.Dual ℂ Y) (dL : Module.Dual ℂ Y),
      (∀ y, HasDerivAt (fun t => L t y) (dL y) 0) ∧
      (∀ v, L 0 (M v)=dotProductEquiv ℂ V ((atParam N 0).col ()) v) ∧
      (∀ t, e.eval t≠0 →
        M.dualMap (L t) ∈ ((ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator ∧
        ∀ (T : Matrix D V ℂ), T *ᵥ (atParam N t).col ()=0 →
          T *ᵥ ((dotProductEquiv ℂ V).symm (M.dualMap (L t)))=0) ∧
      ∀ v ∈ ker (atParam F 0).mulVecLin, dL (M (X *ᵥ v))=l (dF *ᵥ v) := by
  let dN := pCoeff 1 N-s • atParam N 0
  have hN1 : pCoeff 1 N=s • atParam N 0+dN := by simp only [dN,add_sub_cancel]
  obtain ⟨L,dL,hL,hEval,hRes⟩ :=
    canonical_quotient_section_jet592 F X N e he hF hN M hM hRad s dF dN hF1 hN1 l hl
  refine ⟨L,dL,hL,?_ ,?_ ,hRes⟩
  · intro v
    simpa using hEval 0 he v
  · intro t ht
    have hE : M.dualMap (L t)=(1-s*t) • dotProductEquiv ℂ V ((atParam N t).col ()) := by
      apply LinearMap.ext
      intro v
      exact hEval t ht v
    rw [hE]
    refine ⟨Submodule.smul_mem _ _ (hN t ht),?_⟩
    intro T hT
    rw [map_smul,LinearEquiv.symm_apply_apply,Matrix.mulVec_smul,hT,smul_zero]

#print axioms shared_section_quotient_jet616
end
end RectangularH3.Projective.MotionLift
