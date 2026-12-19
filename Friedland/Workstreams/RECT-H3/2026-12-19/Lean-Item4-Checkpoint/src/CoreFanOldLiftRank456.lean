import CoreFanTensorUpper403
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
open scoped TensorProduct
noncomputable section

variable {C P W I : Type*}
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
  [AddCommGroup P] [Module ℂ P]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Actual labelled generators before projection by the conormal. -/
def labelledLift456 (z : I → C) (J : I → Submodule ℂ W) :=
  Submodule.span ℂ {v | ∃ (i : I) (u : J i), z i ⊗ₜ[ℂ] (u : W) = v}

/-- Project the labelled tangent image by the one literal conormal.
The exact loss is the dimension of its tensor kernel, not a bound by
a new independently chosen subspace. -/
theorem actual_old_lift_rank456 {D : Type*}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (T : C →ₗ[ℂ] P) (hT : Function.Surjective T)
    (z : I → C) (J : I → Submodule ℂ W)
    (F : D →ₗ[ℂ] C ⊗[ℂ] W) (hF : range F = labelledLift456 z J)
    (hk : ker (TensorProduct.map T (LinearMap.id : W →ₗ[ℂ] W)) ≤ range F) :
    finrank ℂ (labelledLift456 (T ∘ z) J) + finrank ℂ (ker F) +
      (finrank ℂ C - finrank ℂ P) * finrank ℂ W = finrank ℂ D := by
  let A := TensorProduct.map T (LinearMap.id : W →ₗ[ℂ] W)
  let U := range F
  have ha : Function.Surjective A :=
    TensorProduct.map_surjective hT Function.surjective_id
  have hA (i : I) (v : J i) : A (z i ⊗ₜ[ℂ] (v:W)) = (T ∘ z) i ⊗ₜ[ℂ] (v:W) := by
    exact TensorProduct.map_tmul _ _ _ _
  have hm : U.map A = labelledLift456 (T ∘ z) J := by
    rw [show U = range F from rfl,hF,labelledLift456,Submodule.map_span,labelledLift456]
    congr 1
    ext v
    constructor
    · rintro ⟨_,⟨i,u,rfl⟩,rfl⟩
      exact ⟨i,u,(hA i u).symm⟩
    · rintro ⟨i,u,rfl⟩
      exact ⟨_,⟨i,u,rfl⟩,hA i u⟩
  have hker : ker (A.domRestrict U) = (ker A).comap U.subtype := LinearMap.ker_domRestrict _ _
  have h := (A.domRestrict U).finrank_range_add_finrank_ker
  rw [hker,(Submodule.comapSubtypeEquivOfLe hk).finrank_eq] at h
  change finrank ℂ (range (A.comp U.subtype)) + finrank ℂ (ker A) = finrank ℂ U at h
  rw [LinearMap.range_comp, Submodule.range_subtype,hm] at h
  have hglobal := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ha,finrank_top,Module.finrank_tensorProduct,
    Module.finrank_tensorProduct] at hglobal
  have hp : finrank ℂ P ≤ finrank ℂ C := LinearMap.finrank_le_finrank_of_surjective hT
  have hδ : finrank ℂ (ker A) = (finrank ℂ C - finrank ℂ P) * finrank ℂ W := by
    rw [Nat.sub_mul]
    omega
  have h0 := F.finrank_range_add_finrank_ker
  change finrank ℂ U + finrank ℂ (ker F) = finrank ℂ D at h0
  omega

#print axioms actual_old_lift_rank456
end
end RectangularH3.FortyEight.SmallWide
