import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local24 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=6) data (24 : Fin 30)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local25 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=6) data (25 : Fin 30)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local26 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=6) data (26 : Fin 30)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local27 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=6) data (27 : Fin 30)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66
