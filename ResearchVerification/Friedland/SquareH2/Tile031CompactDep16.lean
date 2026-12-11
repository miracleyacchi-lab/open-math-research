import ResearchVerification.Friedland.SquareH2.Tile031CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dep_block16 (a : Fin 12) :
    ∀ u : Fin 3,shortProd (A d) d ((rowCode 6 1 1).symm (rowInBlock 16 a)) u=0 := by
  fin_cases a <;> decide +kernel

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile31
