import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_15Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_15
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local0 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=9) data (0 : Fin 5)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local1 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=9) data (1 : Fin 5)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local2 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=9) data (2 : Fin 5)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local3 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=9) data (3 : Fin 5)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_15
