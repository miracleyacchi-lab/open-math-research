import BandCoordinateData1458
namespace RectangularH3.BandCoordinate1458
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def row0 (i : Fin 4) : Fin 17 := ⟨0+i.val, by omega⟩
private theorem cells0 : ∀ (i : Fin 4) (w : Fin 51),
    (∑ k : Fin 17, u (row0 i) k * physicalNat k w) % 1009 = rhs (row0 i) w := by
  decide +kernel
theorem physical_normalization0_1458 (i : Fin 4) (w : Fin 51) :
    (∑ k : Fin 17, (u (row0 i) k : ZMod 1009) * physical k w) = (rhs (row0 i) w : ZMod 1009) := by
  have h := congrArg (Nat.cast : Nat → ZMod 1009) (cells0 i w)
  rw [ZMod.natCast_mod] at h
  simpa [physicalNat, physical, Nat.cast_sum, Nat.cast_mul] using h
#print axioms physical_normalization0_1458
end RectangularH3.BandCoordinate1458
