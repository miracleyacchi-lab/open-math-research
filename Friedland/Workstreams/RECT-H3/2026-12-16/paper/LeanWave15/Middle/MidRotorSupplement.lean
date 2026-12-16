import MidRotorFrozen
import MidRotorRest

namespace RectangularH3.Packet.Rotor
def FullSelection (a b c : ℕ) : Prop := Frozen a b c ∨ extensionFrozen a b c

theorem grid_selection {a b c : ℕ} (hs : Strict a b c) (h : FullSelection a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h
  · exact grid_frozen hs h
  exact extensiongrid_frozen hs h

#print axioms grid_selection
end RectangularH3.Packet.Rotor
