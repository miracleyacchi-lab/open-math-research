import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15Part0PackedData

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded8_15.Part0
open Matrix PackedRectangular1009
open EvenSeededReduced EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code88 : code (88 : Fin 90)=PackedProduct.packNat (base 90)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 88 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod88 : rowCheck (1 : Matrix (Fin 90) (Fin 90) (ZMod 1009)) V code 88 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code89 : code (89 : Fin 90)=PackedProduct.packNat (base 90)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 89 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod89 : rowCheck (1 : Matrix (Fin 90) (Fin 90) (ZMod 1009)) V code 89 := by
  unfold rowCheck
  decide +kernel

end ResearchVerification.Friedland.SquareH2.EvenSeeded8_15.Part0
