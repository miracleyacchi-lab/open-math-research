import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross12 : ∀ c : Fin 69, (12 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (12 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross13 : ∀ c : Fin 69, (13 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (13 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross14 : ∀ c : Fin 69, (14 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (14 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross15 : ∀ c : Fin 69, (15 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (15 : Fin 69) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
