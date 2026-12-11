import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross20 : ∀ c : Fin 27, (20 : Fin 27) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=10) data (20 : Fin 27) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross21 : ∀ c : Fin 27, (21 : Fin 27) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=10) data (21 : Fin 27) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross22 : ∀ c : Fin 27, (22 : Fin 27) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=10) data (22 : Fin 27) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross23 : ∀ c : Fin 27, (23 : Fin 27) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=10) data (23 : Fin 27) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60
