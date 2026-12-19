import CoreFanFrameComplements594
import Mathlib.LinearAlgebra.Isomorphisms

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section

/-- The normalized outer derivative is a coordinate representation of
the genuine quotient derivative, via an exact linear equivalence. -/
theorem outer_motion_coordinates595 {Q I D : Type} [Fintype Q] [Fintype I] [Fintype D]
    [DecidableEq Q] [DecidableEq I] [DecidableEq D]
    (F : Matrix Q I ℂ) (V : Matrix Q D ℂ) (L : Matrix I Q ℂ) (π : Matrix D Q ℂ)
    (hF : Function.Injective F.mulVecLin)
    (hπF : π*F=0) (hπV : π*V=1) (hSplit : F*L+V*π=1) :
    let Z := range F.mulVecLin
    let eF := LinearEquiv.ofInjective F.mulVecLin hF
    ∃ e : (Z →ₗ[ℂ] ((Q → ℂ) ⧸ Z)) ≃ₗ[ℂ] Matrix D I ℂ,
      ∀ (d : Z →ₗ[ℂ] ((Q → ℂ) ⧸ Z)) (B : Matrix Q I ℂ),
        (∀ x, d (eF x)=Z.mkQ (B *ᵥ x)) → e d=π*B := by
  classical
  dsimp only
  let Z := range F.mulVecLin
  let eF := LinearEquiv.ofInjective F.mulVecLin hF
  have hker : ker π.mulVecLin=Z := by
    apply le_antisymm
    · intro v hv
      have hz : π *ᵥ v=0 := mem_ker.mp hv
      have he := congrArg (fun A : Matrix Q Q ℂ => A *ᵥ v) hSplit
      rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero,
        add_zero,Matrix.one_mulVec] at he
      exact ⟨L *ᵥ v,he⟩
    · rintro _ ⟨v,rfl⟩
      apply mem_ker.mpr
      change π *ᵥ (F *ᵥ v)=0
      rw [Matrix.mulVec_mulVec,hπF,Matrix.zero_mulVec]
  have hS : Function.Surjective π.mulVecLin := by
    intro v
    refine ⟨V *ᵥ v,?_⟩
    change π *ᵥ (V *ᵥ v)=v
    rw [Matrix.mulVec_mulVec,hπV,Matrix.one_mulVec]
  let eq := Submodule.Quotient.equiv Z (ker π.mulVecLin) (LinearEquiv.refl ℂ (Q → ℂ))
    (by rw [LinearEquiv.refl_toLinearMap,Submodule.map_id,hker])
  let eQ := eq.trans (π.mulVecLin.quotKerEquivOfSurjective hS)
  let e := (eF.symm.arrowCongr eQ).trans Matrix.toLin'.symm
  refine ⟨e,fun d B hd => ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  rw [show e d=Matrix.toLin'.symm ((eF.symm.arrowCongr eQ) d) from rfl,
    Matrix.toLin'.apply_symm_apply,LinearEquiv.arrowCongr_apply,LinearEquiv.symm_symm]
  change eQ (d (eF x)) = (π*B).mulVecLin x
  rw [hd]
  change π *ᵥ (B *ᵥ x)=(π*B) *ᵥ x
  exact Matrix.mulVec_mulVec _ _ _

/-- Passing to the common matrix coordinates preserves the entire
rank of the lower-bound differential, not only its values on a basis. -/
theorem outer_motion_rank_transport595 {U A B : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (e : A ≃ₗ[ℂ] B) (d : U →ₗ[ℂ] A) :
    finrank ℂ (range (e.toLinearMap.comp d))=finrank ℂ (range d) := by
  rw [LinearMap.range_comp,LinearEquiv.finrank_map_eq]

#print axioms outer_motion_coordinates595
#print axioms outer_motion_rank_transport595
end
end RectangularH3.FortyEight.SmallWide
