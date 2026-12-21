import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! A last linear-algebra consumer for §8.51: a selected block is the
image of its genuinely free third-vector arguments. An independent
quotient representative therefore lifts through that same block, not
through some unrelated family of independent coordinates. -/
namespace RectangularH3.X2

variable {R F ι : Type*} [Field R] [AddCommGroup F] [Module R F]
  [FiniteDimensional R F]

theorem quotient_representatives_lift_0113
    (H₀ : Submodule R F) (Z : ι → Type*)
    [∀ u, AddCommGroup (Z u)] [∀ u, Module R (Z u)]
    (columns : ∀ u, Z u →ₗ[R] F)
    (selected : Fin (Module.finrank R (F ⧸ H₀)) ↪ ι)
    (v : Fin (Module.finrank R (F ⧸ H₀)) → F ⧸ H₀)
    (hmember : ∀ j, v j ∈ LinearMap.range (H₀.mkQ.comp (columns (selected j))))
    (hind : LinearIndependent R v) :
    ∃ z : ∀ j, Z (selected j), H₀ ⊔
      Submodule.span R (Set.range (fun j => columns (selected j) (z j)))=⊤ := by
  classical
  choose z hz using hmember
  refine ⟨z,?_⟩
  rw [← Submodule.map_mkQ_eq_top,Submodule.map_span]
  have he : H₀.mkQ '' Set.range (fun j => columns (selected j) (z j)) = Set.range v := by
    ext u
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hj⟩
      exact ⟨j, (hz j).symm.trans hj⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, hz j⟩
  rw [he]
  exact hind.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)

#print axioms quotient_representatives_lift_0113
end RectangularH3.X2
