import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4PackedData

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009
open EvenSeededReduced EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code48 : code (48 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 48 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod48 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 48 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code49 : code (49 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 49 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod49 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 49 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code50 : code (50 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 50 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod50 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 50 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code51 : code (51 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 51 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod51 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 51 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code52 : code (52 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 52 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod52 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 52 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code53 : code (53 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 53 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod53 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 53 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code54 : code (54 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 54 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod54 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 54 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code55 : code (55 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 55 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod55 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 55 := by
  unfold rowCheck
  decide +kernel

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
