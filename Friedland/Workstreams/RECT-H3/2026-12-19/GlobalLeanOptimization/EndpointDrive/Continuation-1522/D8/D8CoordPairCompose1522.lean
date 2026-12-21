import D8CoordPairReceipts1522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
theorem reduced_pair_kernel1522 (v : Fin 114 → ZMod 1009)
    (hv : A1522.mulVec v = 0) :
    Matrix.mulVec reducedN (fun f => v (colEq (.inr f))) = v :=
  RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
    (K:=ZMod 1009) (I:=Fin 57) (P:=Fin 57) (F:=Fin 57) (C:=Fin 114)
    A1522 reducedN L1522 colEq free_read1522 normalization_table1522 v hv
#print axioms reduced_pair_kernel1522
end RectangularH3.D8Coordinate1522
