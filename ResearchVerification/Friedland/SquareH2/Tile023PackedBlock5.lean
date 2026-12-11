import ResearchVerification.Friedland.SquareH2.Tile023PackedData

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile23
open ResearchVerification.Friedland.SquareH2.PackedProduct
open Matrix

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dep_block5 (a : Fin 21) :
    ∀ u : Fin 3,shortProd (A d) d ((rowCode 5 1 2).symm (rowInBlock 5 a)) u=0 := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code_block5 (a : Fin 21) :
    uCode (rowInBlock 5 a)=packNat (base 189)
      (fun j => (upperM (rowInBlock 5 a) j).val) := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem product_block5 (a : Fin 21) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode (rowInBlock 5 a) := by
  unfold rowCheck
  fin_cases a <;> decide +kernel

#print axioms dep_block5
#print axioms code_block5
#print axioms product_block5
end ResearchVerification.Friedland.SatelliteJetTemplates.Tile23
