import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3PackedData

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009
open EvenSeededReduced EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code104 : code (104 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 104 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod104 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 104 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code105 : code (105 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 105 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod105 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 105 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code106 : code (106 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 106 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod106 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 106 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code107 : code (107 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 107 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod107 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 107 := by
  unfold rowCheck
  decide +kernel

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
