import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross32 : ∀ c : Fin 38, (32 : Fin 38) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=12) data (32 : Fin 38) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross33 : ∀ c : Fin 38, (33 : Fin 38) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=12) data (33 : Fin 38) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross34 : ∀ c : Fin 38, (34 : Fin 38) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=12) data (34 : Fin 38) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross35 : ∀ c : Fin 38, (35 : Fin 38) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=12) data (35 : Fin 38) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83
