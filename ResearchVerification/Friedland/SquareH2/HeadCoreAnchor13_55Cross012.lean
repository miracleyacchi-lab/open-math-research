import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross12 : ∀ c : Fin 24, (12 : Fin 24) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=13) data (12 : Fin 24) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross13 : ∀ c : Fin 24, (13 : Fin 24) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=13) data (13 : Fin 24) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross14 : ∀ c : Fin 24, (14 : Fin 24) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=13) data (14 : Fin 24) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross15 : ∀ c : Fin 24, (15 : Fin 24) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=13) data (15 : Fin 24) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55
