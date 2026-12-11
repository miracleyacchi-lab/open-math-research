import ResearchVerification.Friedland.SquareH2.Tile039CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supports : Respects d := by
  unfold Respects markAllowed
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stages : StagesOK (h:=6) (t:=8) (j:=3) (e:=0) (f:=108) (p:=1) sel 416 4 := by
  unfold StagesOK
  decide +kernel


end ResearchVerification.Friedland.SatelliteJetTemplates.Tile39
