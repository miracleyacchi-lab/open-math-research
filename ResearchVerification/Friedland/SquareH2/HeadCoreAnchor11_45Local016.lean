import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_45Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_45
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local16 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=5) data (16 : Fin 20)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local17 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=5) data (17 : Fin 20)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local18 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=5) data (18 : Fin 20)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local19 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=5) data (19 : Fin 20)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_45
