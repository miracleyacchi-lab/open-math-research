import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedData

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009
open EvenSeededReduced EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code24 : code (24 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 24 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod24 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 24 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code25 : code (25 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 25 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod25 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 25 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code26 : code (26 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 26 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod26 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 26 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code27 : code (27 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 27 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod27 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 27 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code28 : code (28 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 28 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod28 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 28 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code29 : code (29 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 29 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod29 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 29 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code30 : code (30 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 30 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod30 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 30 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code31 : code (31 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 31 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod31 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 31 := by
  unfold rowCheck
  decide +kernel

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
