import ResearchVerification.Friedland.SquareH2.Tile038CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile38

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supports : Respects d := by
  unfold Respects markAllowed
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stages : StagesOK (h:=5) (t:=5) (j:=3) (e:=0) (f:=75) (p:=7) sel 313 20 := by
  unfold StagesOK
  decide +kernel


end ResearchVerification.Friedland.SatelliteJetTemplates.Tile38
