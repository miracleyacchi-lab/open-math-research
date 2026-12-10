import ResearchVerification.Friedland.SquareH2.Tile014PackedData

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile14

open ResearchVerification.Friedland.SquareH2.PackedProduct

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code_block1 (i : Fin 48) :
    uCode (rowInBlock 1 i)=packNat (base 144)
      (fun j => (upperM (rowInBlock 1 i) j).val) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem product_block1 (i : Fin 48) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode (rowInBlock 1 i) := by
  unfold rowCheck
  fin_cases i <;> decide +kernel

#print axioms code_block1
#print axioms product_block1

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile14
