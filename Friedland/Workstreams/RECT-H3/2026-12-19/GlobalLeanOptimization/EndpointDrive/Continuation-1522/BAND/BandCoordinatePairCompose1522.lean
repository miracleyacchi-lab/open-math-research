import BandCoordinatePairNorm1522
import BandNormalizedKernelBridge1200
namespace RectangularH3.BandCoordinate1458
open Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
set_option maxHeartbeats 140000 in
theorem reduced_pair_kernel1522 (v : Fin 51 → ZMod 1009)
    (hv : Matrix.mulVec (physical : Matrix (Fin 17) (Fin 51) (ZMod 1009)) v = 0) :
    reducedN.mulVec (fun f => v (columnEquiv (.inr f))) = v :=
  RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
    (K:=ZMod 1009) (I:=Fin 17) (P:=Fin 17) (F:=Fin 34) (C:=Fin 51)
    A1522 reducedN L1522 columnEquiv freeTyped1522 normTyped1522 v hv
#print axioms reduced_pair_kernel1522
end RectangularH3.BandCoordinate1458
