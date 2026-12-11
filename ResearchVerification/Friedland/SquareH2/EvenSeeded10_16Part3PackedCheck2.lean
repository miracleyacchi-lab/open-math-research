import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3PackedData

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009
open EvenSeededReduced EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code16 : code (16 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 16 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod16 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 16 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code17 : code (17 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 17 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod17 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 17 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code18 : code (18 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 18 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod18 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 18 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code19 : code (19 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 19 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod19 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 19 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code20 : code (20 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 20 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod20 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 20 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code21 : code (21 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 21 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod21 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 21 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code22 : code (22 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 22 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod22 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 22 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code23 : code (23 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 23 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod23 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 23 := by
  unfold rowCheck
  decide +kernel

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
