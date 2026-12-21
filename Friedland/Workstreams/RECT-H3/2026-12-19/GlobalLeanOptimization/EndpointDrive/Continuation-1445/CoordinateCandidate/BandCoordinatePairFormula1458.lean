import BandCoordinatePairData1458
namespace RectangularH3.BandCoordinate1458
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem normPivot : ∀ (i j : Fin 17),
    rhs i (columnEquiv (.inl j)) = if i=j then 1 else 0 := by decide +kernel
theorem normFree : ∀ (i : Fin 17) (f : Fin 34),
    rhs i (columnEquiv (.inr f)) = (1009 - nn (columnEquiv (.inl i)) f) % 1009 := by
  decide +kernel
#print axioms normPivot
#print axioms normFree
end RectangularH3.BandCoordinate1458
