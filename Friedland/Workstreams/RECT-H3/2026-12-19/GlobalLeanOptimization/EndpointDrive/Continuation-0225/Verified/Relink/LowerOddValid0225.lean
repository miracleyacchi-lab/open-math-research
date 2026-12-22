import LowerOddPhysical0143
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

/-- Only the intersection of the new construction and the uncovered side of
the old OddPencil gate is used as a cut. -/
def lowerOddBoundaryHit0225 : Scope := fun a b c =>
  ∃ h m : ℕ, 3≤h ∧ m+1=h*(h-1) ∧ a=2*h+1 ∧ b=2*m+1 ∧ c=2*m+2*h

theorem valid_lower_odd_boundary0225 : Valid lowerOddBoundaryHit0225 := by
  rintro a b c _ ⟨h,m,hh,hm,rfl,rfl,rfl⟩
  change GridSpan (2*h+1) (2*m+1) (2*m+2*h) (expected (2*h+1) (2*m+1) (2*m+2*h))
  rw [EarlyTransport46.LowerOdd0143.expected_odd_even_boundary0143 hh]
  exact EarlyTransport46.LowerOdd0143.grid_odd_even_boundary0143 hh hm.ge

#print axioms valid_lower_odd_boundary0225
end RectangularH3.Backwards107
