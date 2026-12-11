import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stack_checked :
    HeadCorePackedCheck.stackOK (coreMatrix (a:=9) (q:=12) (h:=4) (k:=4) data)
      (localMatrix data) (by decide) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28
