import ElevenMarkedNormalization

namespace RectangularH3.ElevenCore

/-- Extend an independent marked family to a basis, retaining the
marked indices as a subset of the resulting basis index set. -/
theorem marked_basis_extension
    {J V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : J → V) (hv : LinearIndependent ℂ v) :
    ∃ (s : Set V) (b : Basis s ℂ V) (e : J ↪ s),
      ∀ j, b (e j) = v j := by
  classical
  have h := hv.linearIndependent_subtype_range
  let s := h.extend (Set.subset_univ (Set.range v))
  let b := Basis.extend h
  refine ⟨_, b, ?_, ?_⟩
  · exact ⟨fun j => ⟨v j, h.subset_extend (Set.subset_univ _) ⟨j,rfl⟩⟩,
      fun i j he => hv.injective (congrArg Subtype.val he)⟩
  · intro j
    exact Basis.extend_apply_self _ _

theorem eleven_marked_bases
    (z : Fin 13 → ℂ) (hz : Function.Injective z) :
    (∃ (s : Set (Fin 9 → ℂ)) (b : Basis s ℂ (Fin 9 → ℂ))
      (e : (Unit ⊕ Fin 5) ↪ s),
      ∀ j, b (e j) = coeffCoordinates 9 (markedLeftPoly z j)) ∧
    (∃ (s : Set (Fin 6 → ℂ)) (b : Basis s ℂ (Fin 6 → ℂ))
      (e : (Unit ⊕ Fin 5) ↪ s),
      ∀ j, b (e j) = coeffCoordinates 6 (markedRightPoly z j)) := by
  exact ⟨marked_basis_extension _ (marked_left_coordinates_independent z hz),
    marked_basis_extension _ (marked_right_coordinates_independent z hz)⟩

end RectangularH3.ElevenCore
