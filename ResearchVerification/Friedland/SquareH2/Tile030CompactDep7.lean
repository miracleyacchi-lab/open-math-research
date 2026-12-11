import ResearchVerification.Friedland.SquareH2.Tile030CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dep_block7 (a : Fin 16) :
    ∀ u : Fin 3,shortProd (A d) d ((rowCode 6 1 0).symm (rowInBlock 7 a)) u=0 := by
  fin_cases a <;> decide +kernel

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile30
