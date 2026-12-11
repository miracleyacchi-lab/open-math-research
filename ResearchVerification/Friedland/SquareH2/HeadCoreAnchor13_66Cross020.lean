import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross20 : ∀ c : Fin 30, (20 : Fin 30) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=6) data (20 : Fin 30) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross21 : ∀ c : Fin 30, (21 : Fin 30) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=6) data (21 : Fin 30) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross22 : ∀ c : Fin 30, (22 : Fin 30) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=6) data (22 : Fin 30) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross23 : ∀ c : Fin 30, (23 : Fin 30) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=6) data (23 : Fin 30) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66
