import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RectangularH3.SharedSpine
open TensorProduct Module LinearMap
open scoped TensorProduct BigOperators

variable {P S : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup S] [Module ℂ S]

/-- Selected labels in EFFECTIVE_OUTER §1, with their original distinct
contact subspaces in the *same* second tensor factor S. -/
noncomputable def selectedTerm {w : ℕ} (F : Fin w → P) (J : Fin w → Submodule ℂ S) :
    (∀ i, J i) →ₗ[ℂ] P ⊗[ℂ] S :=
  ∑ i, (TensorProduct.mk ℂ P S (F i)).comp ((J i).subtype.comp (LinearMap.proj i))

theorem selectedTerm_apply {w : ℕ} (F : Fin w → P) (J : Fin w → Submodule ℂ S)
    (v : ∀ i, J i) :
    selectedTerm F J v = ∑ i, F i ⊗ₜ[ℂ] (v i : S) := by
  simp only [selectedTerm, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.proj_apply, TensorProduct.mk_apply]

theorem selectedTerm_injective {w : ℕ} (F : Fin w → P) (J : Fin w → Submodule ℂ S)
    (hF : LinearIndependent ℂ F) : Function.Injective (selectedTerm F J) := by
  classical
  intro v v' hv
  funext i
  let U : Submodule ℂ P := Submodule.span ℂ (F '' {i}ᶜ)
  obtain ⟨φ,hφ,hU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show F i ∉ U from hF.notMem_span i) inferInstance
  let extract : P ⊗[ℂ] S →ₗ[ℂ] S :=
    (TensorProduct.lid ℂ S).toLinearMap.comp (TensorProduct.map φ LinearMap.id)
  have hzero : ∀ l : Fin w, l ≠ i → φ (F l) = 0 := by
    intro l hl
    have hlU : F l ∈ U := Submodule.subset_span ⟨l, by simpa using hl, rfl⟩
    have hmem : φ (F l) ∈ U.map φ := Submodule.mem_map_of_mem hlU
    simpa only [hU, Submodule.mem_bot] using hmem
  have hr : ∀ u : (∀ j, J j), extract (selectedTerm F J u) = φ (F i) • (u i : S) := by
    intro u
    rw [selectedTerm_apply, map_sum, Finset.sum_eq_single i]
    · simp [extract]
    · intro l _ hl
      simp [extract, hzero l hl]
    · simp
  have hh := congrArg extract hv
  rw [hr,hr] at hh
  exact Subtype.ext (smul_right_injective S hφ hh)

/-- Selected contact arms furnish the actual wm reserve inside the kernel
of projection to (P/C₀) ⊗ S. Membership in the contact tensor space M
is explicit for each selected original label. -/
theorem selected_contact_kernel_dim {w m : ℕ}
    [FiniteDimensional ℂ P] [FiniteDimensional ℂ S]
    (F : Fin w → P) (J : Fin w → Submodule ℂ S)
    (hF : LinearIndependent ℂ F) (hJ : ∀ i, finrank ℂ (J i) = m)
    (C₀ : Submodule ℂ P) (hC₀ : ∀ i, F i ∈ C₀)
    (M : Submodule ℂ (P ⊗[ℂ] S))
    (hM : ∀ i (v : J i), F i ⊗ₜ[ℂ] (v : S) ∈ M) :
    w*m ≤ finrank ℂ ↥(M ⊓ LinearMap.ker (TensorProduct.map C₀.mkQ (LinearMap.id : S →ₗ[ℂ] S))) := by
  classical
  let _ : FiniteDimensional ℂ (P ⊗[ℂ] S) := Module.Finite.of_basis
    ((Module.finBasis ℂ P).tensorProduct (Module.finBasis ℂ S))
  let Q := TensorProduct.map C₀.mkQ (LinearMap.id : S →ₗ[ℂ] S)
  have hker : ∀ v, selectedTerm F J v ∈ M ⊓ LinearMap.ker Q := by
    intro v
    rw [selectedTerm_apply]
    refine ⟨Submodule.sum_mem _ (fun i _ => hM i (v i)), ?_⟩
    change Q (∑ i, F i ⊗ₜ[ℂ] (v i : S)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have h0 : C₀.mkQ (F i) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (hC₀ i)
    simp [Q, h0]
  have hle : LinearMap.range (selectedTerm F J) ≤ M ⊓ LinearMap.ker Q := by
    rintro _ ⟨v,rfl⟩
    exact hker v
  have hd : finrank ℂ (∀ i, J i) = w*m := by
    rw [Module.finrank_pi_fintype]
    simp [hJ]
  rw [← hd, (LinearEquiv.ofInjective _ (selectedTerm_injective F J hF)).finrank_eq]
  exact Submodule.finrank_mono hle

#print axioms selectedTerm_injective
#print axioms selected_contact_kernel_dim
end RectangularH3.SharedSpine
