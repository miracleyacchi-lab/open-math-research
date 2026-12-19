import CoreFanPhysicalChart595Probe
import Mathlib.LinearAlgebra.Matrix.Dual
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section
set_option maxHeartbeats 160000 in
theorem actual_outer_residual_to_owned_column_classes_scratch {V U C : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {E w k g D : ℕ}
    (M : V →ₗ[ℂ] (Fin E → ℂ))
    (W Z : Submodule ℂ (Module.Dual ℂ V)) (hZW : Z≤W)
    (q : Module.Dual ℂ (Fin E → ℂ) ≃ₗ[ℂ] W)
    (hQ : ∀ l, (q l).val=M.dualMap l)
    (F : Matrix (Fin E) (Fin w) ℂ) (hF : Function.Injective F.mulVecLin)
    (eZ : Z ≃ₗ[ℂ] range F.mulVecLin)
    (π : Matrix (Fin D) (Fin E) ℂ) (B : Fin k → Matrix (Fin w) (Fin g) ℂ)
    (owner : C → Fin k) (base : C → Fin E → ℂ) :
    let N := Z.comap W.subtype
    let e := q.symm.trans (dotProductEquiv ℂ (Fin E)).symm
    let Dot := dotProductEquiv ℂ (Fin E)
    let eF := LinearEquiv.ofInjective F.mulVecLin hF
    let z (i : Fin w) := eZ.symm (eF (Pi.single i 1))
    (∀ x : N, (eZ ((Submodule.comapSubtypeEquivOfLe hZW) x)).val=e x.val) →
    ∀ (d : U →ₗ[ℂ] (Z →ₗ[ℂ] (W ⧸ N))) (Residual : U → Z → Module.Dual ℂ (Fin E → ℂ) → Prop),
    (∀ u z dl, Residual u z dl → d u z=N.mkQ (q dl)) →
    (∀ u, ∃ (A : Matrix (Fin E) (Fin w) ℂ) (H : Fin k → Matrix (Fin E) (Fin g) ℂ),
      (∀ i z, M.dualMap (Dot (F.col i))=z.val → Residual u z (Dot (A.col i))) ∧
      (∀ i, π*H i=(π*A)*B i) ∧ ∀ i j, base i ⬝ᵥ (H (owner i)).col j=0) →
    ∀ u, ∃ (A : Matrix (Fin E) (Fin w) ℂ) (H : Fin k → Matrix (Fin E) (Fin g) ℂ),
      (∀ i, d u (z i)=N.mkQ (e.symm (A.col i))) ∧
      (∀ i, π*H i=(π*A)*B i) ∧ ∀ i j, base i ⬝ᵥ (H (owner i)).col j=0 := by
  classical
  dsimp only
  intro hEZ d Residual hBack hJets u
  let e := q.symm.trans (dotProductEquiv ℂ (Fin E)).symm
  let eF := LinearEquiv.ofInjective F.mulVecLin hF
  let z (i : Fin w) := eZ.symm (eF (Pi.single i 1))
  let j := Submodule.comapSubtypeEquivOfLe hZW
  obtain ⟨A,H,hRes,hRel,hZero⟩ := hJets u
  refine ⟨A,H,?_,hRel,hZero⟩
  intro i
  have hj : e ((j.symm (z i)).val)=F.col i := by
    rw [← hEZ (j.symm (z i))]
    change (eZ (j (j.symm (z i)))).val=_
    rw [LinearEquiv.apply_symm_apply]
    change (eZ (eZ.symm (eF (Pi.single i 1)))).val=_
    rw [LinearEquiv.apply_symm_apply]
    change F *ᵥ Pi.single i 1=_
    rw [Matrix.mulVec_single_one]
  have hIni : M.dualMap (dotProductEquiv ℂ (Fin E) (F.col i))=(z i).val := by
    rw [← hQ]
    change (e.symm (F.col i)).val=(z i).val
    rw [← hj,LinearEquiv.symm_apply_apply]
    exact congrArg Subtype.val (j.apply_symm_apply _)
  exact hBack u (z i) _ (hRes i (z i) hIni)

#print axioms actual_outer_residual_to_owned_column_classes_scratch
end
end RectangularH3.FortyEight.SmallWide
