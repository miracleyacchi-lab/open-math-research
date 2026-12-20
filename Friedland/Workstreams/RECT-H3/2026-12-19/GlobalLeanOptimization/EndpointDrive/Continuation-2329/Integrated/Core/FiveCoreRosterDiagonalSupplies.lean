import FiveCoreRosterBpCPacket
import FiveCoreSameAPivotRows
import FiveCoreSameBpPivotRows
import FiveCoreSameCPivotRows

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix

private theorem roster_shape_supply_of_local {A B C : ℕ} (g : OriginalRoster A B C)
    (x₀ : Fin (rosterR g) → Fin 6 → ℂ)
    (y₀ : Fin (rosterR g) → Fin (rosterN g) → ℂ)
    (hp : (physicalPivotBlock x₀ y₀ (originalRosterType g).split).det ≠ 0)
    (hr : ∀ i, rosterSelected i →
      Function.Injective (physicalRowChart
        (physicalBlockChart x₀ y₀ (originalRosterType g).split) i).mulVec) :
    ∃ (x : ∀ g : OriginalRoster A B C, Fin (rosterR g) → Fin 6 → ℂ)
      (y : ∀ g : OriginalRoster A B C, Fin (rosterR g) → Fin (rosterN g) → ℂ),
      (physicalPivotBlock (x g) (y g) (originalRosterType g).split).det ≠ 0 ∧
      (∀ i, rosterSelected i →
        Function.Injective (physicalRowChart
          (physicalBlockChart (x g) (y g) (originalRosterType g).split) i).mulVec) := by
  obtain ⟨x,y,hx,hy,_,_⟩ := extend_physical_pair_values g g x₀ y₀ x₀ y₀
    (fun _ => rfl) (fun _ => rfl)
  refine ⟨x,y,?_,?_⟩
  · rw [hx,hy]
    exact hp
  · intro i hi
    rw [hx,hy]
    exact hr i hi

/-- Original A/B′/C nonempty base-pivot and selected-row opens,
from the accepted diagonal same-block receipts. -/
theorem original_roster_diagonal_supplies {A B C : ℕ} (g : OriginalRoster A B C) :
    ∃ (x : ∀ g : OriginalRoster A B C, Fin (rosterR g) → Fin 6 → ℂ)
      (y : ∀ g : OriginalRoster A B C, Fin (rosterR g) → Fin (rosterN g) → ℂ),
      (physicalPivotBlock (x g) (y g) (originalRosterType g).split).det ≠ 0 ∧
      (∀ i, rosterSelected i →
        Function.Injective (physicalRowChart
          (physicalBlockChart (x g) (y g) (originalRosterType g).split) i).mulVec) := by
  let f := Int.castRingHom ℂ
  rcases g with g | g | g
  · apply roster_shape_supply_of_local (.inl g)
      (fun ν i => f (SameAPhysical.x false ν i)) (fun ν j => f (SameAPhysical.y false ν j))
    · change (physicalPivotBlock (fun ν i => f (SameAPhysical.x false ν i))
        (fun ν j => f (SameAPhysical.y false ν j)) (SameAPhysical.split false)).det ≠ 0
      rw [← physicalPivotBlock_map f (SameAPhysical.x false) (SameAPhysical.y false)
        (SameAPhysical.split false)]
      exact SameAPhysical.original_target_pivot_nonzero
    · exact SameAPhysical.literal_sameA_row_onto
  · apply roster_shape_supply_of_local (.inr (.inl g))
      (fun ν i => f (SameBpPhysical.x false ν i)) (fun ν j => f (SameBpPhysical.y false ν j))
    · change (physicalPivotBlock (fun ν i => f (SameBpPhysical.x false ν i))
        (fun ν j => f (SameBpPhysical.y false ν j)) (SameBpPhysical.split false)).det ≠ 0
      rw [← physicalPivotBlock_map f (SameBpPhysical.x false) (SameBpPhysical.y false)
        (SameBpPhysical.split false)]
      exact SameBpPhysical.original_target_pivot_nonzero
    · exact SameBpPhysical.literal_sameBp_row_onto
  · apply roster_shape_supply_of_local (.inr (.inr g))
      (fun ν i => f (SameCPhysical.x false ν i)) (fun ν j => f (SameCPhysical.y false ν j))
    · change (physicalPivotBlock (fun ν i => f (SameCPhysical.x false ν i))
        (fun ν j => f (SameCPhysical.y false ν j)) (SameCPhysical.split false)).det ≠ 0
      rw [← physicalPivotBlock_map f (SameCPhysical.x false) (SameCPhysical.y false)
        (SameCPhysical.split false)]
      exact SameCPhysical.original_target_pivot_nonzero
    · exact SameCPhysical.literal_sameC_row_onto

#print axioms original_roster_diagonal_supplies
end RectangularH3.FiveCorePoles.Cotangent
