import ResearchVerification.Friedland.SquareH2.Tile017PackedData

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile17
open ResearchVerification.Friedland.SquareH2.PackedProduct
open Matrix

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dep_block11 (a : Fin 16) :
    ∀ u : Fin 6,shortProd (A d) d ((rowCode 4 2 2).symm (rowInBlock 11 a)) u=0 := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code_block11 (a : Fin 16) :
    uCode (rowInBlock 11 a)=packNat (base 240)
      (fun j => (upperM (rowInBlock 11 a) j).val) := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem product_block11 (a : Fin 16) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode (rowInBlock 11 a) := by
  unfold rowCheck
  fin_cases a <;> decide +kernel

#print axioms dep_block11
#print axioms code_block11
#print axioms product_block11
end ResearchVerification.Friedland.SatelliteJetTemplates.Tile17
