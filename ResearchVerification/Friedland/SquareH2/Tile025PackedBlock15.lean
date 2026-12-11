import ResearchVerification.Friedland.SquareH2.Tile025PackedData

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile25
open ResearchVerification.Friedland.SquareH2.PackedProduct
open Matrix

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dep_block15 (a : Fin 15) :
    ∀ u : Fin 6,shortProd (A d) d ((rowCode 5 2 1).symm (rowInBlock 15 a)) u=0 := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code_block15 (a : Fin 15) :
    uCode (rowInBlock 15 a)=packNat (base 270)
      (fun j => (upperM (rowInBlock 15 a) j).val) := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem product_block15 (a : Fin 15) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode (rowInBlock 15 a) := by
  unfold rowCheck
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem diag_block15 (a : Fin 15) : upperM (rowInBlock 15 a) (rowInBlock 15 a) ≠ 0 := by
  fin_cases a <;> decide +kernel

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile25
