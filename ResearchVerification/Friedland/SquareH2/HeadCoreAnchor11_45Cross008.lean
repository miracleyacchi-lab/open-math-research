import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_45Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_45
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross8 : ∀ c : Fin 20, (8 : Fin 20) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=5) data (8 : Fin 20) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross9 : ∀ c : Fin 20, (9 : Fin 20) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=5) data (9 : Fin 20) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross10 : ∀ c : Fin 20, (10 : Fin 20) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=5) data (10 : Fin 20) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross11 : ∀ c : Fin 20, (11 : Fin 20) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=5) data (11 : Fin 20) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_45
