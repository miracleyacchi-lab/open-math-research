import ResearchVerification.Friedland.SquareH2.Tile033CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dep_block15 (a : Fin 15) :
    ∀ u : Fin 6,shortProd (A d) d ((rowCode 6 2 0).symm (rowInBlock 15 a)) u=0 := by
  fin_cases a <;> decide +kernel

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile33
