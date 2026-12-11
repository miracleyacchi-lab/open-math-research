import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross8 : ∀ c : Fin 69, (8 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (8 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross9 : ∀ c : Fin 69, (9 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (9 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross10 : ∀ c : Fin 69, (10 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (10 : Fin 69) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross11 : ∀ c : Fin 69, (11 : Fin 69) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data (11 : Fin 69) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
