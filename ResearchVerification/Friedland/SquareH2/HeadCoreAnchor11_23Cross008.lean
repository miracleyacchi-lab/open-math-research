import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross8 : ∀ c : Fin 9, (8 : Fin 9) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=7) data (8 : Fin 9) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23
