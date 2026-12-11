import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local24 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (24 : Fin 73)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local25 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (25 : Fin 73)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local26 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (26 : Fin 73)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local27 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (27 : Fin 73)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153
