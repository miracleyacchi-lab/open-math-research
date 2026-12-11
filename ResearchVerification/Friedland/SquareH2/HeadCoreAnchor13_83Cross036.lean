import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross36 : ∀ c : Fin 38, (36 : Fin 38) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=12) data (36 : Fin 38) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross37 : ∀ c : Fin 38, (37 : Fin 38) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=12) data (37 : Fin 38) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83
