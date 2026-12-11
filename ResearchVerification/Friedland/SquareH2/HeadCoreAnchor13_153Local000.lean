import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local0 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (0 : Fin 73)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local1 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (1 : Fin 73)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local2 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (2 : Fin 73)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local3 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=11) data (3 : Fin 73)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153
