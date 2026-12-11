import ResearchVerification.Friedland.SquareH2.Tile033CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankCheck :
    CompactModularElimination.check (CompactModularElimination.ofMatrix (minor d sel)) trace=true := by
  decide +kernel


end ResearchVerification.Friedland.SatelliteJetTemplates.Tile33
