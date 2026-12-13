import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258DirectLocal

namespace ResearchVerification.Friedland.SquareH2.TorusAnchor13_258

open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stack_checked :
    HeadCorePackedCheck.stackOK (coreMatrix (a:=13) (q:=126) (h:=6) (k:=4) data)
      (localMatrix data) (by decide) (by decide)=true := by
  rw [local_family_fast_eq]
  decide +kernel

end ResearchVerification.Friedland.SquareH2.TorusAnchor13_258
