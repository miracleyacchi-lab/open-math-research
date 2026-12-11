import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross20 : ∀ c : Fin 24, (20 : Fin 24) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=13) data (20 : Fin 24) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross21 : ∀ c : Fin 24, (21 : Fin 24) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=13) data (21 : Fin 24) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross22 : ∀ c : Fin 24, (22 : Fin 24) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=13) data (22 : Fin 24) c)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cross23 : ∀ c : Fin 24, (23 : Fin 24) ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=13) data (23 : Fin 24) c)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55
