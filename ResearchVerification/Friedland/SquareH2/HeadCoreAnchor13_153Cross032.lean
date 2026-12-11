import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross32 : ∀ c : Fin 73, (32 : Fin 73) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=11) data (32 : Fin 73) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross33 : ∀ c : Fin 73, (33 : Fin 73) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=11) data (33 : Fin 73) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross34 : ∀ c : Fin 73, (34 : Fin 73) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=11) data (34 : Fin 73) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross35 : ∀ c : Fin 73, (35 : Fin 73) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=11) data (35 : Fin 73) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153
