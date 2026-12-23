import WidthSeamAll1442
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def widthSeamAllHit1442 : Scope := fun a b c=>c=L a b

theorem valid_width_seam_all1442 : Valid widthSeamAllHit1442 := by
  intro a b c hs hc
  change c=L a b at hc
  subst c
  exact WidthStep.grid_seam_all1442 hs.first hs.ordered₁

theorem width_seam_early1442 {a b c:ℕ}(h:widthSeamAllHit1442 a b c) :
    c≤L a b+4 := by
  change c=L a b at h
  omega
#print axioms valid_width_seam_all1442
#print axioms width_seam_early1442
end RectangularH3.Backwards107
