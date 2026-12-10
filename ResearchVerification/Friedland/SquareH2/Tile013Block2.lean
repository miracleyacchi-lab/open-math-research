import ResearchVerification.Friedland.SquareH2.Tile013Data

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem factor_block2 (i : Fin 42) :
    ∀ j : Fin 126,
      ((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id
        (rowInBlock 2 i) j = (lowerM*upperM) (rowInBlock 2 i) j := by
  fin_cases i <;> decide +kernel

#print axioms factor_block2

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile13
