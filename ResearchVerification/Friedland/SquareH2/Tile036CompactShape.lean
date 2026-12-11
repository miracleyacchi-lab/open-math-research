import ResearchVerification.Friedland.SquareH2.Tile036CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supports : Respects d := by
  unfold Respects markAllowed
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stages : StagesOK (h:=3) (t:=3) (j:=3) (e:=0) (f:=27) (p:=3) sel 219 6 := by
  unfold StagesOK
  decide +kernel


end ResearchVerification.Friedland.SatelliteJetTemplates.Tile36
