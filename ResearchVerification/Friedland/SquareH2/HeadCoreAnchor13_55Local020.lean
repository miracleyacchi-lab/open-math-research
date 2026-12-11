import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local20 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=13) data (20 : Fin 24)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local21 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=13) data (21 : Fin 24)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local22 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=13) data (22 : Fin 24)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local23 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=13) data (23 : Fin 24)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55
