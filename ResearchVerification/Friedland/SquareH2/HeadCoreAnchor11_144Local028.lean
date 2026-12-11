import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local28 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=9) data (28 : Fin 69)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local29 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=9) data (29 : Fin 69)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local30 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=9) data (30 : Fin 69)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local31 :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=9) data (31 : Fin 69)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
