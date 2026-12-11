import ResearchVerification.Friedland.SquareH2.FullSeededSquareCore

namespace ResearchVerification.Friedland.SquareH2.FullSeededSquare

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked14 : verified 14 14 69 (by decide) (by decide) (by decide)=true := by
  decide +kernel

theorem square14 : SquareWidthAnchors.BoundedSquare 14 14 :=
  bounded 14 14 69 (by decide) (by decide) (by decide) (by decide) checked14

#print axioms square14

end ResearchVerification.Friedland.SquareH2.FullSeededSquare
