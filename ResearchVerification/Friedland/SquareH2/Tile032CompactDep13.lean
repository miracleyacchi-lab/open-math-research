import ResearchVerification.Friedland.SquareH2.Tile032CompactInput

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dep_block13 (a : Fin 16) :
    ∀ u : Fin 3,shortProd (A d) d ((rowCode 6 1 2).symm (rowInBlock 13 a)) u=0 := by
  fin_cases a <;> decide +kernel

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile32
