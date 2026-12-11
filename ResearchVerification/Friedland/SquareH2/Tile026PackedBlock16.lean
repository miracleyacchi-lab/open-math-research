import ResearchVerification.Friedland.SquareH2.Tile026PackedData

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile26
open ResearchVerification.Friedland.SquareH2.PackedProduct
open Matrix

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dep_block16 (a : Fin 11) :
    ∀ u : Fin 6,shortProd (A d) d ((rowCode 5 2 2).symm (rowInBlock 16 a)) u=0 := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code_block16 (a : Fin 11) :
    uCode (rowInBlock 16 a)=packNat (base 297)
      (fun j => (upperM (rowInBlock 16 a) j).val) := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem product_block16 (a : Fin 11) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode (rowInBlock 16 a) := by
  unfold rowCheck
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem diag_block16 (a : Fin 11) : upperM (rowInBlock 16 a) (rowInBlock 16 a) ≠ 0 := by
  fin_cases a <;> decide +kernel

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile26
