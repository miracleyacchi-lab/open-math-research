import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local48 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=5) data (48 : Fin 51)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local49 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=5) data (49 : Fin 51)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local50 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=5) data (50 : Fin 51)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108
