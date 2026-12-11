import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Part0PackedData

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_10.Part0
open Matrix PackedRectangular1009
open EvenSeededReduced EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code56 : code (56 : Fin 60)=PackedProduct.packNat (base 60)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 56 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod56 : rowCheck (1 : Matrix (Fin 60) (Fin 60) (ZMod 1009)) V code 56 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code57 : code (57 : Fin 60)=PackedProduct.packNat (base 60)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 57 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod57 : rowCheck (1 : Matrix (Fin 60) (Fin 60) (ZMod 1009)) V code 57 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code58 : code (58 : Fin 60)=PackedProduct.packNat (base 60)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 58 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod58 : rowCheck (1 : Matrix (Fin 60) (Fin 60) (ZMod 1009)) V code 58 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code59 : code (59 : Fin 60)=PackedProduct.packNat (base 60)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 59 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod59 : rowCheck (1 : Matrix (Fin 60) (Fin 60) (ZMod 1009)) V code 59 := by
  unfold rowCheck
  decide +kernel

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_10.Part0
