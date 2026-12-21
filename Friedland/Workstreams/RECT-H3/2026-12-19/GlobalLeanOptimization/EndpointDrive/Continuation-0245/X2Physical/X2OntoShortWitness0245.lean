import X2LeadingShort0203
import X2OntoRefinement0245

namespace RectangularH3.X2
open TensorProduct LinearMap

variable {k E V Z I D : Type*} [Field k] [AddCommGroup E] [Module k E]
  [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]
  [FiniteDimensional k E] [FiniteDimensional k V]

/-- An onto leading short witness with every original projected column
recovered after one fixed postmap. In particular independent rank is retained;
no individual evaluation receives its own second map. -/
theorem leading_short_bank_onto_witness_0245 [Fintype D]
    (mass : E →ₗ[k] k) (w : D → E) (ord : I → E)
    (z : I → Z) (diag : I → D → k)
    (hw : LinearIndependent k w) (hm : ∀ d,mass (w d) = 0)
    (ho : ∀ h,mass (ord h) = 1) (hz : LinearIndependent k z)
    (hc : 1 + Fintype.card D ≤ Module.finrank k V)
    (hdim : Module.finrank k V ≤ Module.finrank k E) :
    ∃ Y : E →ₗ[k] V, Function.Surjective Y ∧
      LinearIndependent k (fun u : Sigma (fun _ : I => Option D) =>
        (match u.2 with
         | none => Y (ord u.1)
         | some d => Y (w d - diag u.1 d • ord u.1)) ⊗ₜ[k] z u.1) := by
  obtain ⟨v,hv⟩ := leading_short_bank_witness_0203 mass w ord z diag hw hm ho hz hc
  obtain ⟨Y,hY,C,hC⟩ := surjective_refinement_0245 v hdim
  have he (x : E) : C (Y x) = v x := LinearMap.congr_fun hC x
  refine ⟨Y,hY,?_⟩
  apply LinearIndependent.of_comp (TensorProduct.map C LinearMap.id)
  have hfun : (TensorProduct.map C LinearMap.id) ∘
      (fun u : Sigma (fun _ : I => Option D) =>
        (match u.2 with
         | none => Y (ord u.1)
         | some d => Y (w d - diag u.1 d • ord u.1)) ⊗ₜ[k] z u.1) =
      (fun u : Sigma (fun _ : I => Option D) =>
        (match u.2 with
         | none => v (ord u.1)
         | some d => v (w d - diag u.1 d • ord u.1)) ⊗ₜ[k] z u.1) := by
    funext u
    obtain ⟨i,d⟩ := u
    cases d <;> simp only [Function.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,he]
  rwa [hfun]

end RectangularH3.X2
#print axioms RectangularH3.X2.leading_short_bank_onto_witness_0245
