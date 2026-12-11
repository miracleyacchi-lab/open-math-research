import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross24 : ∀ c : Fin 69, (24 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (24 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross25 : ∀ c : Fin 69, (25 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (25 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross26 : ∀ c : Fin 69, (26 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (26 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross27 : ∀ c : Fin 69, (27 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (27 : Fin 69) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
