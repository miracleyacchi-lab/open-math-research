import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_27Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_27
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local0 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=16) data (0 : Fin 10)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local1 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=16) data (1 : Fin 10)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local2 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=16) data (2 : Fin 10)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local3 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=16) data (3 : Fin 10)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_27
