import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_12Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_12
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stack_checked :
    HeadCorePackedCheck.stackOK (coreMatrix (a:=9) (q:=4) (h:=4) (k:=6) data)
      (localMatrix data) (by decide) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_12
