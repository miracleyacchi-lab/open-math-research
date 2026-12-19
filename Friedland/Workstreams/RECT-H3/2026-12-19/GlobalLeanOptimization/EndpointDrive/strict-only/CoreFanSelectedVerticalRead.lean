import CoreFanCanonicalVerticalRead597
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section
theorem canonical_matrix_vertical_readback_scratch {I J V Y U : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype V]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
    (A : Matrix I J ℂ) (X : Matrix V J ℂ) (dA : U →ₗ[ℂ] Matrix I J ℂ)
    (M : (V → ℂ) →ₗ[ℂ] Y) (hM : Function.Surjective M)
    (W : Submodule ℂ (Module.Dual ℂ (V → ℂ))) (hW : W=(ker M).dualAnnihilator)
    (Z : Submodule ℂ (Module.Dual ℂ (V → ℂ))) (Q : Z →ₗ[ℂ] Module.Dual ℂ (I → ℂ))
    (dZ : U →ₗ[ℂ] (Z →ₗ[ℂ] (Module.Dual ℂ (V → ℂ) ⧸ Z)))
    (hRead : ∀ u z (z' : Module.Dual ℂ (V → ℂ)),
      (∀ v ∈ ker A.mulVecLin, z' (X *ᵥ v)=Q z (dA u *ᵥ v)) → dZ u z=Z.mkQ z') :
    let N := Z.comap W.subtype
    let j := N.mapQ Z W.subtype le_rfl
    ∀ (d' : U →ₗ[ℂ] (Z →ₗ[ℂ] (W ⧸ N))), (∀ u z, j (d' u z)=dZ u z) →
    ∃ (q : Module.Dual ℂ Y ≃ₗ[ℂ] W), (∀ l, (q l).val=M.dualMap l) ∧
      ∀ u z (dl : Module.Dual ℂ Y),
        (∀ v ∈ ker A.mulVecLin, dl (M (X *ᵥ v))=Q z (dA u *ᵥ v)) →
        d' u z=N.mkQ (q dl) := by
  classical
  dsimp only
  intro d' hj
  obtain ⟨q,hq,hBack⟩ := RectangularH3.Projective.MotionLift.canonical_vertical_read597
    A.mulVecLin X.mulVecLin (Matrix.toLin'.toLinearMap.comp dA) M W hM hW Z Q dZ
    (by
      intro u z z' hh
      apply hRead u z z'
      intro v hv
      simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,Matrix.toLin'_apply,Matrix.mulVecLin_apply] using hh v hv)
  refine ⟨q,hq,?_⟩
  intro u z dl hh
  apply hBack d' hj u z dl
  intro v hv
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,Matrix.toLin'_apply,Matrix.mulVecLin_apply] using hh v hv

#print axioms canonical_matrix_vertical_readback_scratch
end
end RectangularH3.FortyEight.SmallWide
