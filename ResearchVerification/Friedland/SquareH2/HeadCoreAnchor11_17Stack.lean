import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stack_checked :
    HeadCorePackedCheck.stackOK (coreMatrix (a:=11) (q:=6) (h:=5) (k:=8) data)
      (localMatrix data) (by decide) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17
