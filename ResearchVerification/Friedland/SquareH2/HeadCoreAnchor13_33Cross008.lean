import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross8 : ∀ c : Fin 13, (8 : Fin 13) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=15) data (8 : Fin 13) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross9 : ∀ c : Fin 13, (9 : Fin 13) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=15) data (9 : Fin 13) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross10 : ∀ c : Fin 13, (10 : Fin 13) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=15) data (10 : Fin 13) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross11 : ∀ c : Fin 13, (11 : Fin 13) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=15) data (11 : Fin 13) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33
