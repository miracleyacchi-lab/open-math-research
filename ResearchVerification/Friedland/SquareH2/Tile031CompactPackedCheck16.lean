import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedData

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile31
open Matrix ResearchVerification.Friedland.SquareH2.PackedProduct

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code_block16 (i : Fin 12) :
    uCode (rowInBlock 16 i)=packNat (base 216) (fun j => (upperM (rowInBlock 16 i) j).val) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem product_block16 (i : Fin 12) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode (rowInBlock 16 i) := by
  unfold rowCheck
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem diag_block16 (i : Fin 12) :
    upperM (rowInBlock 16 i) (rowInBlock 16 i) ≠ 0 := by
  fin_cases i <;> decide +kernel
end ResearchVerification.Friedland.SatelliteJetTemplates.Tile31
