import WidthFiveShortAll1442
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

/-- This region belongs to both firstAxes and early, but is consumed
once on the original Strict domain. No fictitious new scope or Cap. -/
def fiveShortAllHit1442 : Scope := fun a b c=>a=5 ∧ c=b+1

theorem valid_five_short_all1442 : Valid fiveShortAllHit1442 := by
  rintro a b c hs ⟨rfl,rfl⟩
  exact WidthStep.grid_five_short_all1442 hs.ordered₁

theorem five_short_first_axes_early1442 {a b c:ℕ} (h:fiveShortAllHit1442 a b c) :
    Piece a b c (deficit a b c) ∧ c≤L a b+4 := by
  rcases h with ⟨rfl,rfl⟩
  exact ⟨Piece.firstAxes (by decide),by unfold L;omega⟩

#print axioms valid_five_short_all1442
#print axioms five_short_first_axes_early1442
end RectangularH3.Backwards107
