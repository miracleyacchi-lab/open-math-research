import LowerOddOldGate0143
import EvenSmallShortCut0058
namespace RectangularH3.Backwards107

theorem odd_lower_p24_width0143 {h m : ℕ} (hh : 3≤h)
    (hs : Strict (2*h+1) (2*m+1) (2*m+2*h))
    (hp : scopeAfterEvenSmallShort0058 (2*h+1) (2*m+1) (2*m+2*h)) :
    m<h*(h-1) := by
  by_contra! hm
  have h37 : scopeAfterG29D2425660203 (2*h+1) (2*m+1) (2*m+2*h) :=
    hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hhit : oddPencilActualHit2320 (2*h+1) (2*m+1) (2*m+2*h) :=
    Or.inr (Or.inl (odd_lower_old_gate0143 hh hm hs.ordered₁))
  exact h37.1.1.1.1.1.1.1.2.2 hhit

#print axioms odd_lower_p24_width0143
end RectangularH3.Backwards107
