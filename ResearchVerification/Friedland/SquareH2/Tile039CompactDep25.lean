import ResearchVerification.Friedland.SquareH2.Tile039CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dep_block25 (a : Fin 16) :
    ∀ u : Fin 9,shortProd (A d) d ((rowCode 6 3 0).symm (rowInBlock 25 a)) u=0 := by
  fin_cases a <;> decide +kernel

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile39
