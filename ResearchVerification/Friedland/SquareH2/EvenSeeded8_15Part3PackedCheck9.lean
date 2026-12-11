import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15Part3PackedData

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded8_15.Part3
open Matrix PackedRectangular1009
open EvenSeededReduced EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code72 : code (72 : Fin 74)=PackedProduct.packNat (base 74)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 72 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod72 : rowCheck (1 : Matrix (Fin 74) (Fin 74) (ZMod 1009)) V code 72 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code73 : code (73 : Fin 74)=PackedProduct.packNat (base 74)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 73 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod73 : rowCheck (1 : Matrix (Fin 74) (Fin 74) (ZMod 1009)) V code 73 := by
  unfold rowCheck
  decide +kernel

end ResearchVerification.Friedland.SquareH2.EvenSeeded8_15.Part3
