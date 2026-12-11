import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local64 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (64 : Fin 73)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local65 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (65 : Fin 73)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local66 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (66 : Fin 73)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local67 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (67 : Fin 73)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153
