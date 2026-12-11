import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross48 : ∀ c : Fin 69, (48 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (48 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross49 : ∀ c : Fin 69, (49 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (49 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross50 : ∀ c : Fin 69, (50 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (50 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross51 : ∀ c : Fin 69, (51 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (51 : Fin 69) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
