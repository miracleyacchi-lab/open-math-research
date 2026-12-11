import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross20 : ∀ c : Fin 33, (20 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (20 : Fin 33) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross21 : ∀ c : Fin 33, (21 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (21 : Fin 33) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross22 : ∀ c : Fin 33, (22 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (22 : Fin 33) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross23 : ∀ c : Fin 33, (23 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (23 : Fin 33) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70
