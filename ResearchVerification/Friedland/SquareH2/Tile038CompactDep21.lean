import ResearchVerification.Friedland.SquareH2.Tile038CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile38

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dep_block21 (a : Fin 11) :
    ∀ u : Fin 9,shortProd (A d) d ((rowCode 5 3 0).symm (rowInBlock 21 a)) u=0 := by
  fin_cases a <;> decide +kernel

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile38
