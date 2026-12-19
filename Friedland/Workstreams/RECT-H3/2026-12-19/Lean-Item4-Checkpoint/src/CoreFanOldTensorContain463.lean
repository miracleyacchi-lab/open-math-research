import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

namespace RectangularH3.FortyEight.SmallWide
open LinearMap
open scoped TensorProduct

theorem old_tensor_kernel_containment463 {C P W : Type*}
    [AddCommGroup C] [Module ℂ C] [AddCommGroup P] [Module ℂ P]
    [AddCommGroup W] [Module ℂ W]
    (T : C →ₗ[ℂ] P) (hs : Function.Surjective T)
    (M : Submodule ℂ (C ⊗[ℂ] W))
    (h : ∀ (u : ker T) (v : W), (u:C) ⊗ₜ[ℂ] v ∈ M) :
    ker (TensorProduct.map T (LinearMap.id : W →ₗ[ℂ] W)) ≤ M := by
  change ker (rTensor W T) ≤ M
  rw [(rTensor_exact W T.exact_subtype_ker_map hs).linearMap_ker_eq]
  rintro _ ⟨x,rfl⟩
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact M.zero_mem
  | tmul u v => exact h u v
  | add x y hx hy => rw [map_add]; exact M.add_mem hx hy

#print axioms old_tensor_kernel_containment463
end RectangularH3.FortyEight.SmallWide
