import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_85Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_85
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local24 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=4) data (24 : Fin 40)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local25 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=4) data (25 : Fin 40)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local26 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=4) data (26 : Fin 40)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local27 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=4) data (27 : Fin 40)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_85
