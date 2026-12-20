import FiveCoreSpareCoreMap

namespace RectangularH3.FiveCorePoles.Cotangent

/-- SECTION 3.2: all prescribed values come from one scalar-cell map.
In particular a crossed cell has a single image, while the original
diagonal marks (which are NOT moved to another choice) are killed. -/
theorem fixed_diagonal_common_load
    {M J V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (mark : M → V) (lift : J → V) (load : J → W)
    (indep : LinearIndependent ℂ (Sum.elim mark lift)) :
    ∃ C : V →ₗ[ℂ] W, (∀ m, C (mark m) = 0) ∧ (∀ j, C (lift j) = load j) := by
  obtain ⟨C,hC⟩ := spare_core_map_of_independent_slots
    (Sum.elim mark lift) indep (Sum.elim (fun _ => (0:W)) load)
  exact ⟨C,(fun m => hC (.inl m)),(fun j => hC (.inr j))⟩

#print axioms fixed_diagonal_common_load
end RectangularH3.FiveCorePoles.Cotangent
