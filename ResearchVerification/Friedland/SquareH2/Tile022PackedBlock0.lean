import ResearchVerification.Friedland.SquareH2.Tile022PackedData

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile22

open ResearchVerification.Friedland.SquareH2.PackedProduct

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code_block0 (i : Fin 56) :
    uCode (rowInBlock 0 i)=packNat (base 168)
      (fun j => (upperM (rowInBlock 0 i) j).val) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem product_block0 (i : Fin 56) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode (rowInBlock 0 i) := by
  unfold rowCheck
  fin_cases i <;> decide +kernel

#print axioms code_block0
#print axioms product_block0

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile22
