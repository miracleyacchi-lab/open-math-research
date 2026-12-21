import CyclicReceiverRead2342

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix
open scoped TensorProduct

theorem native_quotient_onto0005 (t : RawYZ2320 → ℂ) :
    Function.Surjective (g29NativeQuotient2320 t) := by
  apply onto_of_supported_rows2342
  intro g u
  obtain ⟨v, hv⟩ := tensor_quotient_onto2320 (yRemoved2320 t g).mkQ (zRemoved2320 t g).mkQ
    (yRemoved2320 t g).mkQ_surjective (zRemoved2320 t g).mkQ_surjective u
  let w := physicalPairCoordinates2320 47 75 v
  refine ⟨embedPhysicalRow2320 g w, ?_⟩
  change nativeReceiverProject2320 (fun g => (yRemoved2320 t g).mkQ)
    (fun g => (zRemoved2320 t g).mkQ) (embedPhysicalRow2320 g w) = _
  rw [native_project_embed2342]
  have hw : (TensorProduct.map (yRemoved2320 t g).mkQ (zRemoved2320 t g).mkQ)
      ((physicalPairCoordinates2320 47 75).symm w) = u := by
    dsimp only [w]
    rw [LinearEquiv.symm_apply_apply, hv]
  rw [hw]

theorem native_proj_head_y_zero0005 (t : RawYZ2320 → ℂ) (g : Fin 25)
    (y : Fin 47 → ℂ) (z : Fin 75 → ℂ) (hy : y ∈ yRemoved2320 t g) :
    pureCyclic2258 (rowDirection2320 g) y z ∈ (g29NativeQuotient2320 t).ker := by
  rw [← embed_tensor_row_pure2320]
  apply LinearMap.mem_ker.mpr
  change nativeReceiverProject2320 (fun g => (yRemoved2320 t g).mkQ)
    (fun g => (zRemoved2320 t g).mkQ)
    (embedPhysicalRow2320 g ((physicalPairCoordinates2320 47 75) (y ⊗ₜ[ℂ] z))) = 0
  rw [native_project_embed2342, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
  have he : (yRemoved2320 t g).mkQ y = 0 :=
    (Submodule.Quotient.mk_eq_zero (yRemoved2320 t g)).mpr hy
  rw [he, TensorProduct.zero_tmul]
  simp

theorem native_proj_head_z_zero0005 (t : RawYZ2320 → ℂ) (g : Fin 25)
    (y : Fin 47 → ℂ) (z : Fin 75 → ℂ) (hz : z ∈ zRemoved2320 t g) :
    pureCyclic2258 (rowDirection2320 g) y z ∈ (g29NativeQuotient2320 t).ker := by
  rw [← embed_tensor_row_pure2320]
  apply LinearMap.mem_ker.mpr
  change nativeReceiverProject2320 (fun g => (yRemoved2320 t g).mkQ)
    (fun g => (zRemoved2320 t g).mkQ)
    (embedPhysicalRow2320 g ((physicalPairCoordinates2320 47 75) (y ⊗ₜ[ℂ] z))) = 0
  rw [native_project_embed2342, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
  have he : (zRemoved2320 t g).mkQ z = 0 :=
    (Submodule.Quotient.mk_eq_zero (zRemoved2320 t g)).mpr hz
  rw [he, TensorProduct.tmul_zero]
  simp

#print axioms native_quotient_onto0005
#print axioms native_proj_head_y_zero0005
#print axioms native_proj_head_z_zero0005
end RectangularH3.G29OneTarget
