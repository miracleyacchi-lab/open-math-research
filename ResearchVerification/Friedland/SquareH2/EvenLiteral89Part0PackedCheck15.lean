import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part0PackedData

namespace ResearchVerification.Friedland.SquareH2.EvenLiteral89.Part0
open Matrix PackedRectangular1009
open EvenLiteralCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code_block15 (i : Fin 9) :
    code (rowInBlock 15 i)=PackedProduct.packNat (base 162)
      (fun j => ((A.map (Int.castRingHom (ZMod 1009))) (rowInBlock 15 i) j).val) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod_block15 (i : Fin 9) :
    rowCheck (1 : Matrix (Fin 162) (Fin 162) (ZMod 1009)) V code (rowInBlock 15 i) := by
  unfold rowCheck
  fin_cases i <;> decide +kernel

end ResearchVerification.Friedland.SquareH2.EvenLiteral89.Part0
