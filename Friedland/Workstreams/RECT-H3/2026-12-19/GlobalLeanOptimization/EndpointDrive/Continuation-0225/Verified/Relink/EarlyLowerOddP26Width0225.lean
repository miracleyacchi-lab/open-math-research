import LowerOddBoundaryCutP250225
import LowerOddScope0143
namespace RectangularH3.Backwards107
theorem odd_lower_p26_width0225 {h m : ℕ} (hh : 3≤h)
    (hs : Strict (2*h+1) (2*m+1) (2*m+2*h))
    (hp : scopeAfterLowerOddBoundary0225 (2*h+1) (2*m+1) (2*m+2*h)) :
    m+1<h*(h-1) := by
  have hu := odd_lower_p24_width0143 hh hs hp.1.1
  by_contra! hn
  exact hp.2.2 ⟨h,m,hh,by omega,rfl,rfl,rfl⟩
#print axioms odd_lower_p26_width0225
end RectangularH3.Backwards107
