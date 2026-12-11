import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stack_checked :
    HeadCorePackedCheck.stackOK (coreMatrix (a:=11) (q:=13) (h:=5) (k:=6) data)
      (localMatrix data) (by decide) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31
