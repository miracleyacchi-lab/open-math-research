import MidSplitClipExtra0
import MidSplitClipGate
namespace RectangularH3.Packet.SplitClip
theorem grid_21_53_134 : GridSpan 21 53 134 (expected 21 53 134) := by
  have h := grid (by decide) verify21_53_134
  exact Boundary.Matching.swap_first h
#print axioms grid_21_53_134
end RectangularH3.Packet.SplitClip
