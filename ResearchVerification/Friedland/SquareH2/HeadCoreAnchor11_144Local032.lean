import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local32 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=9) data (32 : Fin 69)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local33 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=9) data (33 : Fin 69)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local34 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=9) data (34 : Fin 69)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local35 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=9) data (35 : Fin 69)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
