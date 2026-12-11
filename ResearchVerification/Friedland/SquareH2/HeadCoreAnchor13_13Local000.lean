import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_13Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_13
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local0 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=21) data (0 : Fin 3)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local1 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=21) data (1 : Fin 3)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local2 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=21) data (2 : Fin 3)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_13
