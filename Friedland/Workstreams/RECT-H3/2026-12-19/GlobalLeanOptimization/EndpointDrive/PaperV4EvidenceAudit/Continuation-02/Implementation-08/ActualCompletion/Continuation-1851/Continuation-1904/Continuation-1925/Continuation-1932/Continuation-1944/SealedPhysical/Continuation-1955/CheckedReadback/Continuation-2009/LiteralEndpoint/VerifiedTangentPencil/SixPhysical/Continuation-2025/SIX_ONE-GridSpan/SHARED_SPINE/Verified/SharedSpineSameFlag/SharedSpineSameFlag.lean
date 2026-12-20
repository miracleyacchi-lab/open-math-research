import SharedSpineSelectedFlag
import SharedSpineOutsideFlag
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.SharedSpine
open TensorProduct LinearMap Module
open scoped TensorProduct

variable {P S : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup S] [Module ℂ S]

/-- The actual EFFECTIVE_OUTER §1 lower bound on the same contact tensor
space. The selected labels inject in the kernel and the outside labels
give the entire quotient image. Both use the same M, S, and C₀. -/
theorem same_contact_flag_lower {w m s H : ℕ} {ι : Type*}
    [FiniteDimensional ℂ P] [FiniteDimensional ℂ S]
    (F : Fin w → P) (J : Fin w → Submodule ℂ S)
    (hF : LinearIndependent ℂ F) (hJ : ∀ i, finrank ℂ (J i) = m)
    (C₀ : Submodule ℂ P) (hC₀ : ∀ i, F i ∈ C₀)
    (M : Submodule ℂ (P ⊗[ℂ] S))
    (hM : ∀ i (v : J i), F i ⊗ₜ[ℂ] (v : S) ∈ M)
    (Pout : ι → Submodule ℂ P) (Jout : ι → Submodule ℂ S)
    (hspan : (⨆ i, Jout i) = ⊤)
    (honto : ∀ i (u : P ⧸ C₀), ∃ p ∈ Pout i, C₀.mkQ p = u)
    (hMout : ∀ i {p : P} {v : S}, p ∈ Pout i → v ∈ Jout i → p ⊗ₜ[ℂ] v ∈ M)
    (hdim : finrank ℂ (P ⧸ C₀) = s) (hS : finrank ℂ S = H) :
    s*H+w*m ≤ finrank ℂ M := by
  let _ : FiniteDimensional ℂ (P ⊗[ℂ] S) := Module.Finite.of_basis
    ((Module.finBasis ℂ P).tensorProduct (Module.finBasis ℂ S))
  let Q := TensorProduct.map C₀.mkQ (LinearMap.id : S →ₗ[ℂ] S)
  let R := Q.domRestrict M
  have hker := selected_contact_kernel_dim F J hF hJ C₀ hC₀ M hM
  change w*m ≤ finrank ℂ ↥(M ⊓ LinearMap.ker Q) at hker
  have hk : (M ⊓ LinearMap.ker Q).comap M.subtype = LinearMap.ker R := by
    ext z
    change (z.val ∈ M ∧ Q z.val = 0) ↔ Q z.val = 0
    exact and_iff_right z.property
  have hkd : finrank ℂ (LinearMap.ker R) = finrank ℂ ↥(M ⊓ LinearMap.ker Q) := by
    rw [← hk]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have hq : M.map Q = ⊤ := outside_contact_projects_onto C₀ M Pout Jout hspan honto hMout
  have hrd : finrank ℂ (LinearMap.range R) = s*H := by
    change finrank ℂ (LinearMap.range (Q.domRestrict M)) = s*H
    rw [LinearMap.range_domRestrict, hq, finrank_top, Module.finrank_tensorProduct, hdim, hS]
  have hs := R.finrank_range_add_finrank_ker
  rw [hrd, hkd] at hs
  omega

#print axioms same_contact_flag_lower
end RectangularH3.SharedSpine
