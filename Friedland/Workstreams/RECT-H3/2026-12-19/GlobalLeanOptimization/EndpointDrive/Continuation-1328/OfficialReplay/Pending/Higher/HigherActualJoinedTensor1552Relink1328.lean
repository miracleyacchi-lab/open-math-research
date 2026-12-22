import HigherActualJoinedQuotientOnto1552Relink1328
import Mathlib.LinearAlgebra.TensorProduct.Pi

namespace RectangularH3.LowDeficit
open TensorProduct Module RectangularH3.FiveCorePoles.Cotangent
open scoped TensorProduct

/-- Read the joined bank on the original two factor spaces. The linear
transport sends both components of each paired basis vector to the same
left factor times the joined right coordinate. -/
noncomputable def higherJoinedTensor1552
    {I U Y : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y] :
    ((I → ℂ) ⊗[ℂ] (U × Y)) ≃ₗ[ℂ] ((I → U) × (I → Y)) :=
  (TensorProduct.comm ℂ (I → ℂ) (U × Y) ≪≫ₗ
      TensorProduct.piScalarRight ℂ ℂ (U × Y) I).trans
    { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      invFun := fun p i => (p.1 i,p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem higher_joined_tensor_pure1552
    {I U Y : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
    (x : I → ℂ) (u : U) (y : Y) :
    higherJoinedTensor1552 (x ⊗ₜ[ℂ] (u,y)) = (thirdPureRow x u,thirdPureRow x y) := by
  apply Prod.ext <;> funext i <;>
    simp [higherJoinedTensor1552,TensorProduct.piScalarRightHom_tmul,thirdPureRow]

#print axioms higher_joined_tensor_pure1552
end RectangularH3.LowDeficit
