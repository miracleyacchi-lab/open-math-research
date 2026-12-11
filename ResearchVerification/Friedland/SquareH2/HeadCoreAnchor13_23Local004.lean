import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_23Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_23
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local4 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=17) data (4 : Fin 8)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local5 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=17) data (5 : Fin 8)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local6 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=17) data (6 : Fin 8)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local7 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=17) data (7 : Fin 8)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_23
