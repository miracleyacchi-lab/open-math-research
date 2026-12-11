import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local16 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=7) data (16 : Fin 21)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local17 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=7) data (17 : Fin 21)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local18 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=7) data (18 : Fin 21)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local19 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=7) data (19 : Fin 21)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48
