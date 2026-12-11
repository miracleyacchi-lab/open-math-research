import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Input

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local28 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=12) data (28 : Fin 38)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local29 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=12) data (29 : Fin 38)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local30 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=12) data (30 : Fin 38)) (by decide)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local31 :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=12) data (31 : Fin 38)) (by decide)=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83
