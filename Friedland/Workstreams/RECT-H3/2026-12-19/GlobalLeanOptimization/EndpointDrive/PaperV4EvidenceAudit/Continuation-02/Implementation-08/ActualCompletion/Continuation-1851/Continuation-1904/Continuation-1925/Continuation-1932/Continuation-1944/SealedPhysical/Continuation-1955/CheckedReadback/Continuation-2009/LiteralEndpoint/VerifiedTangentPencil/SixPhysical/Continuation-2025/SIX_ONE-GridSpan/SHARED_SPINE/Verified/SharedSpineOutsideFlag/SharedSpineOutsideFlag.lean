import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Quotient.Basic

namespace RectangularH3.SharedSpine
open TensorProduct LinearMap
open scoped TensorProduct

variable {P S : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup S] [Module ℂ S]

/-- Image half of the original EFFECTIVE_OUTER §1 flag. The outside
coefficients project onto P/C₀ separately and the original outside J
span the same S. Therefore the same contact tensor space projects onto
(P/C₀) ⊗ S, not a separate independently chosen configuration. -/
theorem outside_contact_projects_onto {ι : Type*}
    (C₀ : Submodule ℂ P) (M : Submodule ℂ (P ⊗[ℂ] S))
    (Pout : ι → Submodule ℂ P) (Jout : ι → Submodule ℂ S)
    (hspan : (⨆ i, Jout i) = ⊤)
    (honto : ∀ i (u : P ⧸ C₀), ∃ p ∈ Pout i, C₀.mkQ p = u)
    (hM : ∀ i {p : P} {v : S}, p ∈ Pout i → v ∈ Jout i → p ⊗ₜ[ℂ] v ∈ M) :
    M.map (TensorProduct.map C₀.mkQ (LinearMap.id : S →ₗ[ℂ] S)) = ⊤ := by
  let Q := TensorProduct.map C₀.mkQ (LinearMap.id : S →ₗ[ℂ] S)
  let D := M.map Q
  change D = ⊤
  have htmul : ∀ (u : P ⧸ C₀) v, u ⊗ₜ[ℂ] v ∈ D := by
    intro u
    let A := (TensorProduct.mk ℂ (P ⧸ C₀) S) u
    have hsub : ∀ i, Jout i ≤ D.comap A := by
      intro i v hv
      obtain ⟨p,hp,hpr⟩ := honto i u
      change u ⊗ₜ[ℂ] v ∈ D
      refine ⟨p ⊗ₜ[ℂ] v,hM i hp hv,?_⟩
      simp [Q,hpr]
    have hall := iSup_le hsub
    rw [hspan] at hall
    intro v
    exact hall (show v ∈ (⊤ : Submodule ℂ S) from Submodule.mem_top)
  apply top_unique
  intro z _
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul u v => exact htmul u v
  | add x y hx hy => exact Submodule.add_mem _ (hx Submodule.mem_top) (hy Submodule.mem_top)

#print axioms outside_contact_projects_onto
end RectangularH3.SharedSpine
