import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258Input

namespace ResearchVerification.Friedland.SquareH2.TorusAnchor13_258

open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local_checked (b : Fin 126) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=4) data b) (by decide)=true := by
  fin_cases b <;> decide +kernel

end ResearchVerification.Friedland.SquareH2.TorusAnchor13_258
