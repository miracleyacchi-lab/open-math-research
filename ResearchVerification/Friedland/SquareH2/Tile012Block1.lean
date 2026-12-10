import ResearchVerification.Friedland.SquareH2.Tile012Data

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem factor_block1 (i : Fin 36) :
    ∀ j : Fin 108,
      ((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id
        (rowInBlock 1 i) j = (lowerM*upperM) (rowInBlock 1 i) j := by
  fin_cases i <;> decide +kernel

#print axioms factor_block1

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile12
