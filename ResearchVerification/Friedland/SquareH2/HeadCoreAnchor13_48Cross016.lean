import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross16 : ∀ c : Fin 21, (16 : Fin 21) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=7) data (16 : Fin 21) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross17 : ∀ c : Fin 21, (17 : Fin 21) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=7) data (17 : Fin 21) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross18 : ∀ c : Fin 21, (18 : Fin 21) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=7) data (18 : Fin 21) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross19 : ∀ c : Fin 21, (19 : Fin 21) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=7) data (19 : Fin 21) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48
