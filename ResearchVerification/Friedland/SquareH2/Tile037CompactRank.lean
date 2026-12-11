import ResearchVerification.Friedland.SquareH2.Tile037CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankCheck :
    CompactModularElimination.check (CompactModularElimination.ofMatrix (minor d sel)) trace=true := by
  decide +kernel


end ResearchVerification.Friedland.SatelliteJetTemplates.Tile37
