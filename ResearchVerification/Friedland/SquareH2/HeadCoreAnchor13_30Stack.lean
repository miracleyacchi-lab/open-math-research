import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stack_checked :
    HeadCorePackedCheck.stackOK (coreMatrix (a:=13) (q:=12) (h:=6) (k:=9) data)
      (localMatrix data) (by decide) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30
