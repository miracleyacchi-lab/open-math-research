import ResearchVerification.Friedland.SquareH2.Tile035CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dep_block17 (a : Fin 15) :
    ∀ u : Fin 6,shortProd (A d) d ((rowCode 6 2 2).symm (rowInBlock 17 a)) u=0 := by
  fin_cases a <;> decide +kernel

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile35
