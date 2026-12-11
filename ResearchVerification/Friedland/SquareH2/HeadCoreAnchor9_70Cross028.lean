import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross28 : ∀ c : Fin 33, (28 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (28 : Fin 33) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross29 : ∀ c : Fin 33, (29 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (29 : Fin 33) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross30 : ∀ c : Fin 33, (30 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (30 : Fin 33) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross31 : ∀ c : Fin 33, (31 : Fin 33) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data (31 : Fin 33) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70
