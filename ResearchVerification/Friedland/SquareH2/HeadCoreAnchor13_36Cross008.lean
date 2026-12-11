import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_36Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_36
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross8 : ∀ c : Fin 15, (8 : Fin 15) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=8) data (8 : Fin 15) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross9 : ∀ c : Fin 15, (9 : Fin 15) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=8) data (9 : Fin 15) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross10 : ∀ c : Fin 15, (10 : Fin 15) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=8) data (10 : Fin 15) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross11 : ∀ c : Fin 15, (11 : Fin 15) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=8) data (11 : Fin 15) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_36
