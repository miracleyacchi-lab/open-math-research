import FiveCoreRosterBpCPacket
import FiveCoreSameAFirstThree
import FiveCoreSameBpFirstThree
import FiveCoreSameCFirstThree

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix

private theorem roster_firstThree_of_local {A B C : ℕ} (g : OriginalRoster A B C)
    (x₀ : Fin (rosterR g) → Fin 6 → ℂ)
    (y₀ : Fin (rosterR g) → Fin (rosterN g) → ℂ)
    (hp : Function.Surjective (physicalFirstThreeRows
      (physicalBlockChart x₀ y₀ (originalRosterType g).split)).mulVec) :
    ∃ (x : ∀ g : OriginalRoster A B C, Fin (rosterR g) → Fin 6 → ℂ)
      (y : ∀ g : OriginalRoster A B C, Fin (rosterR g) → Fin (rosterN g) → ℂ),
      Function.Surjective (physicalFirstThreeRows
        (physicalBlockChart (x g) (y g) (originalRosterType g).split)).mulVec := by
  obtain ⟨x,y,hx,hy,_,_⟩ := extend_physical_pair_values g g x₀ y₀ x₀ y₀
    (fun _ => rfl) (fun _ => rfl)
  exact ⟨x,y,by rw [hx,hy]; exact hp⟩

/-- The three original row groups have a nonempty *local* physical
surjectivity open for each original A/B′/C block. -/
theorem original_roster_firstThree {A B C : ℕ} (g : OriginalRoster A B C) :
    ∃ (x : ∀ g : OriginalRoster A B C, Fin (rosterR g) → Fin 6 → ℂ)
      (y : ∀ g : OriginalRoster A B C, Fin (rosterR g) → Fin (rosterN g) → ℂ),
      Function.Surjective (physicalFirstThreeRows
        (physicalBlockChart (x g) (y g) (originalRosterType g).split)).mulVec := by
  rcases g with g | g | g
  · exact roster_firstThree_of_local (.inl g) (fun ν i => (SameAPhysical.x false ν i : ℂ))
      (fun ν j => (SameAPhysical.y false ν j : ℂ)) SameAPhysical.literal_sameA_first_three_onto
  · exact roster_firstThree_of_local (.inr (.inl g)) (fun ν i => (SameBpPhysical.x false ν i : ℂ))
      (fun ν j => (SameBpPhysical.y false ν j : ℂ)) SameBpPhysical.literal_sameBp_first_three_onto
  · exact roster_firstThree_of_local (.inr (.inr g)) (fun ν i => (SameCPhysical.x false ν i : ℂ))
      (fun ν j => (SameCPhysical.y false ν j : ℂ)) SameCPhysical.literal_sameC_first_three_onto

#print axioms original_roster_firstThree
end RectangularH3.FiveCorePoles.Cotangent
