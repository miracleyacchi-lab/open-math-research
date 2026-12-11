import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local32 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (32 : Fin 73)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local33 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (33 : Fin 73)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local34 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (34 : Fin 73)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local35 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (35 : Fin 73)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153
