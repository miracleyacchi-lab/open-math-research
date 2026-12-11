import ResearchVerification.Friedland.SquareH2.Tile036CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dep_block24 (a : Fin 9) :
    ∀ u : Fin 9,shortProd (A d) d ((rowCode 3 3 0).symm (rowInBlock 24 a)) u=0 := by
  fin_cases a <;> decide +kernel

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile36
