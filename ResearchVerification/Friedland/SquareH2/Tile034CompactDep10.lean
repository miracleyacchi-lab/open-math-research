import ResearchVerification.Friedland.SquareH2.Tile034CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dep_block10 (a : Fin 15) :
    ∀ u : Fin 6,shortProd (A d) d ((rowCode 6 2 1).symm (rowInBlock 10 a)) u=0 := by
  fin_cases a <;> decide +kernel

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile34
