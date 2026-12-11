import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2PackedData

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009
open EvenSeededReduced EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code104 : code (104 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 104 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod104 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 104 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code105 : code (105 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 105 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod105 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 105 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code106 : code (106 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 106 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod106 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 106 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code107 : code (107 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 107 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod107 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 107 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code108 : code (108 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 108 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod108 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 108 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code109 : code (109 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 109 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod109 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 109 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code110 : code (110 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 110 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod110 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 110 := by
  unfold rowCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code111 : code (111 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 111 j).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod111 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 111 := by
  unfold rowCheck
  decide +kernel

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
