import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross16 : ∀ c : Fin 24, (16 : Fin 24) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=13) data (16 : Fin 24) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross17 : ∀ c : Fin 24, (17 : Fin 24) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=13) data (17 : Fin 24) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross18 : ∀ c : Fin 24, (18 : Fin 24) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=13) data (18 : Fin 24) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross19 : ∀ c : Fin 24, (19 : Fin 24) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=13) data (19 : Fin 24) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55
