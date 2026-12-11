import ResearchVerification.Friedland.SquareH2.Tile024PackedData

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile24
open ResearchVerification.Friedland.SquareH2.PackedProduct
open Matrix

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dep_block18 (a : Fin 9) :
    ∀ u : Fin 6,shortProd (A d) d ((rowCode 5 2 0).symm (rowInBlock 18 a)) u=0 := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code_block18 (a : Fin 9) :
    uCode (rowInBlock 18 a)=packNat (base 243)
      (fun j => (upperM (rowInBlock 18 a) j).val) := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem product_block18 (a : Fin 9) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode (rowInBlock 18 a) := by
  unfold rowCheck
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem diag_block18 (a : Fin 9) : upperM (rowInBlock 18 a) (rowInBlock 18 a) ≠ 0 := by
  fin_cases a <;> decide +kernel

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile24
