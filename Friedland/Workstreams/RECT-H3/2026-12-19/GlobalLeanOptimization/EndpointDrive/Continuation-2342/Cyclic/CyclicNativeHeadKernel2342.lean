import CyclicHeadAssembly2320
import CyclicRawHeadData2342

namespace RectangularH3.G29OneTarget
open LinearMap
open scoped BigOperators TensorProduct
/-- Exact quotient of the true own Y and current-plus-predecessor Z
spans, without choosing either quotient's chart. -/
noncomputable def g29NativeQuotient2320 (t : RawYZ2320 → ℂ) :=
  nativeReceiverProject2320 (fun g => (yRemoved2320 t g).mkQ) (fun g => (zRemoved2320 t g).mkQ)

theorem physical_seed_head_closes_of_span2342 (t : RawYZ2320 → ℂ)
    (hSpan : ∀ g : Fin 25, Submodule.span ℂ
      (Set.range (Sum.elim (yBank2320 t g) (yBank2320 t (ownerPrev2320 g)))) = ⊤)
    (S : Submodule ℂ (TensorIndex 25 47 75 → ℂ))
    (hY : ∀ g j z, pureCyclic2258 (rowDirection2320 g) (yBank2320 t g j) z ∈ S)
    (hOwn : ∀ g y j, pureCyclic2258 (rowDirection2320 g) y (zBank2320 t g j) ∈ S)
    (hPrev : ∀ g j u, pureCyclic2258 (rowDirection2320 g)
      (yBank2320 t (ownerPrev2320 g) j) (zBank2320 t (ownerPrev2320 g) u) ∈ S) :
    (g29NativeQuotient2320 t).ker ≤ S := by
  apply native_head_contains_all_receiver_kernel2320
    (fun g => (yRemoved2320 t g).mkQ) (fun g => (zRemoved2320 t g).mkQ)
    (fun g => (yRemoved2320 t g).mkQ_surjective) (fun g => (zRemoved2320 t g).mkQ_surjective)
  · intro g y hy z
    have hL : yRemoved2320 t g ≤ S.comap
        ((embedTensorRow2320 g).comp ((TensorProduct.mk ℂ _ _).flip z)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change embedTensorRow2320 g (yBank2320 t g j ⊗ₜ[ℂ] z) ∈ S
      rw [embed_tensor_row_pure2320]
      exact hY g j z
    rw [Submodule.ker_mkQ] at hy
    have hh := hL hy
    change embedTensorRow2320 g (y ⊗ₜ[ℂ] z) ∈ S at hh
    rwa [embed_tensor_row_pure2320] at hh
  · intro g z hz y
    have hStep (u : Fin (M (ownerPrev2320 g).val)) :
        pureCyclic2258 (rowDirection2320 g) y (zBank2320 t (ownerPrev2320 g) u) ∈ S := by
      have hh := predecessor_strip_complete2320 (yBank2320 t g) (yBank2320 t (ownerPrev2320 g))
        (zBank2320 t (ownerPrev2320 g) u) (hSpan g)
        (S.comap (embedTensorRow2320 g))
        (fun j => by
          change embedTensorRow2320 g (yBank2320 t g j ⊗ₜ[ℂ] zBank2320 t (ownerPrev2320 g) u) ∈ S
          rw [embed_tensor_row_pure2320]
          exact hY _ _ _)
        (fun j => by
          change embedTensorRow2320 g (yBank2320 t (ownerPrev2320 g) j ⊗ₜ[ℂ]
            zBank2320 t (ownerPrev2320 g) u) ∈ S
          rw [embed_tensor_row_pure2320]
          exact hPrev _ _ _) y
      change embedTensorRow2320 g (y ⊗ₜ[ℂ] zBank2320 t (ownerPrev2320 g) u) ∈ S at hh
      rwa [embed_tensor_row_pure2320] at hh
    have hL : zRemoved2320 t g ≤ S.comap ((embedTensorRow2320 g).comp (TensorProduct.mk ℂ _ _ y)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      rcases j with j|j
      · change embedTensorRow2320 g (y ⊗ₜ[ℂ] zBank2320 t g j) ∈ S
        rw [embed_tensor_row_pure2320]
        exact hOwn _ _ _
      · change embedTensorRow2320 g (y ⊗ₜ[ℂ] zBank2320 t (ownerPrev2320 g) j) ∈ S
        rw [embed_tensor_row_pure2320]
        exact hStep j
    rw [Submodule.ker_mkQ] at hz
    have hh := hL hz
    change embedTensorRow2320 g (y ⊗ₜ[ℂ] z) ∈ S at hh
    rwa [embed_tensor_row_pure2320] at hh

#print axioms physical_seed_head_closes_of_span2342
end RectangularH3.G29OneTarget
