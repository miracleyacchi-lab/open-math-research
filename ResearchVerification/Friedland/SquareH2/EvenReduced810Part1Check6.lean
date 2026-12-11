import ResearchVerification.Friedland.SquareH2.EvenReduced810Part1Data

namespace ResearchVerification.Friedland.SquareH2.EvenReduced810.Part1
open Matrix PackedRectangular1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code48 : code (48 : Fin 52)=PackedProduct.packNat (base 52)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 48 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod48 : rowCheck (1 : Matrix (Fin 52) (Fin 52) (ZMod 1009)) V code 48 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code49 : code (49 : Fin 52)=PackedProduct.packNat (base 52)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 49 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod49 : rowCheck (1 : Matrix (Fin 52) (Fin 52) (ZMod 1009)) V code 49 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code50 : code (50 : Fin 52)=PackedProduct.packNat (base 52)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 50 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod50 : rowCheck (1 : Matrix (Fin 52) (Fin 52) (ZMod 1009)) V code 50 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code51 : code (51 : Fin 52)=PackedProduct.packNat (base 52)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 51 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod51 : rowCheck (1 : Matrix (Fin 52) (Fin 52) (ZMod 1009)) V code 51 := by
  unfold rowCheck
  decide +kernel

end ResearchVerification.Friedland.SquareH2.EvenReduced810.Part1
