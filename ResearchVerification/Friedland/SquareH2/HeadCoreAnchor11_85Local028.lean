import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_85Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_85
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local28 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=4) data (28 : Fin 40)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local29 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=4) data (29 : Fin 40)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local30 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=4) data (30 : Fin 40)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local31 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=4) data (31 : Fin 40)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_85
