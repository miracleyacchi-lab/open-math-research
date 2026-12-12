import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16FastLayout
import ResearchVerification.Friedland.SquareH2.PackedRowDigits1009
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4PackedData

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009
open EvenSeededReduced EvenReducedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code0 : code (0 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 0 j).val) := by
  unfold A
  rw [layout_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod0 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 0 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code1 : code (1 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 1 j).val) := by
  unfold A
  rw [layout_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod1 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 1 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code2 : code (2 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 2 j).val) := by
  unfold A
  rw [layout_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod2 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 2 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code3 : code (3 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 3 j).val) := by
  unfold A
  rw [layout_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod3 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 3 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code4 : code (4 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 4 j).val) := by
  unfold A
  rw [layout_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod4 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 4 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code5 : code (5 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 5 j).val) := by
  unfold A
  rw [layout_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod5 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 5 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code6 : code (6 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 6 j).val) := by
  unfold A
  rw [layout_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod6 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 6 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code7 : code (7 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 7 j).val) := by
  unfold A
  rw [layout_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod7 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 7 := by
  unfold rowCheck V
  rw [PackedRowDigits1009.rowSum_eq]
  decide +kernel

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
