import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross28 : ∀ c : Fin 30, (28 : Fin 30) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=6) data (28 : Fin 30) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross29 : ∀ c : Fin 30, (29 : Fin 30) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=6) data (29 : Fin 30) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66
