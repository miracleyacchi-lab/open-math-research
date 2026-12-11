import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Part3PackedData

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_10.Part3
open Matrix PackedRectangular1009
open EvenSeededReduced EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code64 : code (64 : Fin 66)=PackedProduct.packNat (base 66)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 64 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod64 : rowCheck (1 : Matrix (Fin 66) (Fin 66) (ZMod 1009)) V code 64 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code65 : code (65 : Fin 66)=PackedProduct.packNat (base 66)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 65 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod65 : rowCheck (1 : Matrix (Fin 66) (Fin 66) (ZMod 1009)) V code 65 := by
  unfold rowCheck
  decide +kernel

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_10.Part3
