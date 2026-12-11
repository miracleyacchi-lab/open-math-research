import ResearchVerification.Friedland.SquareH2.Tile030CompactPackedData

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile30
open Matrix ResearchVerification.Friedland.SquareH2.PackedProduct

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code_block3 (i : Fin 16) :
    uCode (rowInBlock 3 i)=packNat (base 192) (fun j => (upperM (rowInBlock 3 i) j).val) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem product_block3 (i : Fin 16) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode (rowInBlock 3 i) := by
  unfold rowCheck
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem diag_block3 (i : Fin 16) :
    upperM (rowInBlock 3 i) (rowInBlock 3 i) ≠ 0 := by
  fin_cases i <;> decide +kernel
end ResearchVerification.Friedland.SatelliteJetTemplates.Tile30
