import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stack_checked :
    HeadCorePackedCheck.stackOK (coreMatrix (a:=11) (q:=10) (h:=6) (k:=12) data)
      (localMatrix data) (by decide) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26
