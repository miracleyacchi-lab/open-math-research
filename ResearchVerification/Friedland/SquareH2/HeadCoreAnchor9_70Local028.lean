import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local28 :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=4) (k:=3) data (28 : Fin 33)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local29 :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=4) (k:=3) data (29 : Fin 33)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local30 :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=4) (k:=3) data (30 : Fin 33)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local31 :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=4) (k:=3) data (31 : Fin 33)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70
