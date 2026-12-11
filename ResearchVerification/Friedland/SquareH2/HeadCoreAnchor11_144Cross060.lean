import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross60 : ∀ c : Fin 69, (60 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (60 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross61 : ∀ c : Fin 69, (61 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (61 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross62 : ∀ c : Fin 69, (62 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (62 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross63 : ∀ c : Fin 69, (63 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (63 : Fin 69) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
