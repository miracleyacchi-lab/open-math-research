import ResearchVerification.Friedland.SquareH2.Tile030CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supports : Respects d := by
  unfold Respects markAllowed
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stages : StagesOK (h:=6) (t:=8) (j:=1) (e:=0) (f:=0) (p:=2) sel 184 0 := by
  unfold StagesOK
  decide +kernel


end ResearchVerification.Friedland.SatelliteJetTemplates.Tile30
