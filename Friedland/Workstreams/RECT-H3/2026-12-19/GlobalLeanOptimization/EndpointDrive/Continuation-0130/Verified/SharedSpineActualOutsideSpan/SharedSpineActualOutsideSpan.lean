import SharedSpineContactIdentity
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
open scoped TensorProduct
variable {C P S : Type*} [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup S] [Module ℂ S]

/-- In the actual proper-support contact configuration, the remaining
contact spaces span S for the very same selected w labels. No appeal to
generic rank symmetry is needed here: a nonzero kernel vector escapes
the span of labels whose F_i values are independent. -/
theorem actual_outside_contact_span_of_pure_lifts
    {r w : ℕ} (z : Fin r → C) (J : Fin r → Submodule ℂ S) (T : C →ₗ[ℂ] P)
    (a : Fin w ↪ Fin r)
    (ha : LinearIndependent ℂ (fun i => T (z (a i))))
    (hProper : finrank ℂ (LinearMap.range T) < finrank ℂ C)
    (hLift : LinearMap.range ((LinearMap.ker T).subtype.rTensor S) ≤ LinearMap.range (selectedTerm z J)) :
    (⨆ i : {i : Fin r // i ∉ Set.range a}, J i.val) = ⊤ := by
  classical
  let A : Submodule ℂ C := Submodule.span ℂ (Set.range (fun i => z (a i)))
  have hK : 0 < finrank ℂ (LinearMap.ker T) := by
    have h := LinearMap.finrank_range_add_finrank_ker T
    omega
  have hKb : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hK
    omega
  obtain ⟨e, heker, heN⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKb
  have he : e ∉ A := by
    intro he'
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp he'
    have he0 : T e = 0 := LinearMap.mem_ker.mp heker
    have ht : ∑ i, c i • T (z (a i)) = 0 := by
      simpa only [map_sum,map_smul,he0] using congrArg T hc
    have hz := Fintype.linearIndependent_iff.mp ha c ht
    apply heN
    rw [← hc]
    simp [hz]
  obtain ⟨ℓ,hℓ,hℓA⟩ := Submodule.exists_dual_map_eq_bot_of_notMem he inferInstance
  have hO (i : Fin w) : ℓ (z (a i)) = 0 := by
    have hmem := Submodule.mem_map_of_mem (f := ℓ)
      (Submodule.subset_span (Set.mem_range_self i) : z (a i) ∈ A)
    rwa [hℓA,Submodule.mem_bot] at hmem
  let B : Submodule ℂ S := ⨆ i : {i : Fin r // i ∉ Set.range a}, J i.val
  apply le_antisymm le_top
  intro v _
  have hlift : e ⊗ₜ[ℂ] v ∈ LinearMap.range (selectedTerm z J) := by
    apply hLift
    exact ⟨(⟨e,heker⟩ : LinearMap.ker T) ⊗ₜ[ℂ] v, LinearMap.rTensor_tmul ..⟩
  obtain ⟨u,hu⟩ := hlift
  let L : C ⊗[ℂ] S →ₗ[ℂ] S :=
    TensorProduct.lift (ℓ.smulRight (LinearMap.id : S →ₗ[ℂ] S))
  have hL (x : C) (y : S) : L (x ⊗ₜ[ℂ] y) = ℓ x • y := by simp [L]
  have hsum : ∑ i, ℓ (z i) • (u i).val ∈ B := by
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ Set.range a
    · obtain ⟨j,rfl⟩ := hi
      simp [hO]
    · exact B.smul_mem _ (le_iSup (fun j : {i : Fin r // i ∉ Set.range a} => J j.val)
          ⟨i,hi⟩ (u i).property)
  have heq := congrArg L hu
  rw [selectedTerm_apply,map_sum,hL] at heq
  simp only [hL] at heq
  have hv : ℓ e • v ∈ B := heq ▸ hsum
  simpa only [smul_smul,inv_mul_cancel₀ hℓ,one_smul] using B.smul_mem (ℓ e)⁻¹ hv

#print axioms actual_outside_contact_span_of_pure_lifts
end RectangularH3.SharedSpine
