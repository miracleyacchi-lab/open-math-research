import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local40 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=5) data (40 : Fin 51)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local41 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=5) data (41 : Fin 51)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local42 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=5) data (42 : Fin 51)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local43 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=5) data (43 : Fin 51)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108
