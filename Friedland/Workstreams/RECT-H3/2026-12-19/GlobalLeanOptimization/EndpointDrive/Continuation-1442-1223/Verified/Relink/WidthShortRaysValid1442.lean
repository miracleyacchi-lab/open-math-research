import WidthSevenShortOdd1442
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

/-- Five new parity rays all consume true bases and the same actual
width implication. The formulas are exactly in the original Scope. -/
def widthShortRaysHit1442 : Scope := fun a b c =>
  (a=5 ∧ c=b+2 ∧ b%2=0) ∨
  (a=6 ∧ c=b+3 ∧ b%2=1) ∨
  (a=7 ∧ c=b+2 ∧ b%2=1) ∨
  (a=8 ∧ c=b+5 ∧ b%2=1) ∨
  (a=12 ∧ c=b+9 ∧ b%2=1)

theorem valid_width_short_rays1442 : Valid widthShortRaysHit1442 := by
  intro a b c hs h
  rcases h with h|h|h|h|h
  · obtain ⟨rfl,rfl,he⟩:=h
    exact WidthStep.grid_five_short_even1442 hs.ordered₁ he
  · obtain ⟨rfl,rfl,he⟩:=h
    exact WidthStep.grid_six_short_odd1442 hs.ordered₁ he
  · obtain ⟨rfl,rfl,he⟩:=h
    exact WidthStep.grid_seven_short_odd1442 hs.ordered₁ he
  · obtain ⟨rfl,rfl,he⟩:=h
    exact WidthStep.grid_eight_short_odd1442 hs.ordered₁ he
  · obtain ⟨rfl,rfl,he⟩:=h
    exact WidthStep.grid_twelve_short_odd1442 hs.ordered₁ he

/-- Original firstAxes/early leaf condition, without assuming a
singleton or modifying any ancestor Cap. -/
theorem width_short_rays_first_axes_early1442 {a b c:ℕ}(h:widthShortRaysHit1442 a b c) :
    Piece a b c (deficit a b c) ∧ c<L a b := by
  unfold widthShortRaysHit1442 at h
  rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;>
    exact ⟨Piece.firstAxes (by decide),by unfold L;omega⟩
#print axioms valid_width_short_rays1442
#print axioms width_short_rays_first_axes_early1442
end RectangularH3.Backwards107
