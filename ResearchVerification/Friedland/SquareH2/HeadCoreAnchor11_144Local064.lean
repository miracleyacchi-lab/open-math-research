import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local64 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=9) data (64 : Fin 69)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local65 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=9) data (65 : Fin 69)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local66 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=9) data (66 : Fin 69)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local67 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=9) data (67 : Fin 69)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
