import ResearchVerification.Friedland.SquareH2.Tile034CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankCheck :
    CompactModularElimination.check (CompactModularElimination.ofMatrix (minor d sel)) trace=true := by
  decide +kernel


end ResearchVerification.Friedland.SatelliteJetTemplates.Tile34
