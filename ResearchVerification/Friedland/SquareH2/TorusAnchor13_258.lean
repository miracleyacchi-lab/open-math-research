import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258Local
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258Stack
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258Cross

namespace ResearchVerification.Friedland.SquareH2.TorusAnchor13_258

open HeadCoreFactorPort

theorem square : SquareWidthAnchors.BoundedSquare 13 258 :=
  HeadCoreFactorPort.bounded 13 258 126 6 4 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square

end ResearchVerification.Friedland.SquareH2.TorusAnchor13_258
