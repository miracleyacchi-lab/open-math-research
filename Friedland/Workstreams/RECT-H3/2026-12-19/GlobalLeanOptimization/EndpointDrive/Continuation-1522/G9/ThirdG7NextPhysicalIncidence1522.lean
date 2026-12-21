import ThirdG7DonorResidual1445

namespace RectangularH3.ThirdG9
open Matrix
variable {K I J P A B : Type*} [Field K]
  [Fintype I] [Fintype J] [Fintype P] [DecidableEq P]

/-- Following an actual selected centre, a future literal mark sees precisely
the old tests and the two new crosses, not any independent resampling.
The two membership tests are in the updated physical-coordinate spans. -/
theorem donor_next_centre_incidence_readback
    (M : Matrix I J K) (r : P → I) (c : P → J) (hr : M.rank = Fintype.card P)
    (hp : (M.submatrix r c).det ≠ 0) (U : A → I → K) (V : B → J → K)
    (x z : I → K) (y w : J → K) :
    let X' := Submodule.span K (Set.range fun a : Option A =>
      donorFirstCoords M c (a.elim x U))
    let Y' := Submodule.span K (Set.range fun b : Option B =>
      donorDualCoords (donorSecondCoords M r c (b.elim y V)))
    (donorFirstCoords M c z ∈ Y'.dualCoannihilator ∧
      donorDualCoords (donorSecondCoords M r c w) ∈ X'.dualAnnihilator ∧
      donorDualCoords (donorSecondCoords M r c w) (donorFirstCoords M c z) = 0) ↔
    ((∀ b, dotProduct z (M *ᵥ V b) = 0) ∧
      (∀ a, dotProduct (U a) (M *ᵥ w) = 0) ∧
      dotProduct z (M *ᵥ y) = 0 ∧ dotProduct x (M *ᵥ w) = 0 ∧
      dotProduct z (M *ᵥ w) = 0) := by
  dsimp only
  rw [donor_first_annihilator_read M r c hr hp (fun b : Option B => b.elim y V) z,
    donor_second_annihilator_read M r c hr hp (fun a : Option A => a.elim x U) w]
  change ((_ ∧ _ ∧ dotProduct (donorFirstCoords M c z) (donorSecondCoords M r c w) = 0) ↔ _)
  rw [← donor_coords_literal_eval M r c hr hp z w]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨fun b => h₁ (some b), fun a => h₂ (some a), h₁ none, h₂ none, h₃⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨fun b => b.rec h₃ h₁, fun a => a.rec h₄ h₂, h₅⟩

#print axioms donor_next_centre_incidence_readback
end RectangularH3.ThirdG9
