import ResearchVerification.Friedland.SquareH2.Tile037CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supports : Respects d := by
  unfold Respects markAllowed
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stages : StagesOK (h:=4) (t:=4) (j:=3) (e:=0) (f:=48) (p:=5) sel 264 12 := by
  unfold StagesOK
  decide +kernel


end ResearchVerification.Friedland.SatelliteJetTemplates.Tile37
