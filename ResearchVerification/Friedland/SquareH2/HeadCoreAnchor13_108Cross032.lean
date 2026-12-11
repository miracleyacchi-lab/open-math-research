import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross32 : ∀ c : Fin 51, (32 : Fin 51) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=5) data (32 : Fin 51) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross33 : ∀ c : Fin 51, (33 : Fin 51) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=5) data (33 : Fin 51) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross34 : ∀ c : Fin 51, (34 : Fin 51) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=5) data (34 : Fin 51) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross35 : ∀ c : Fin 51, (35 : Fin 51) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=5) data (35 : Fin 51) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108
