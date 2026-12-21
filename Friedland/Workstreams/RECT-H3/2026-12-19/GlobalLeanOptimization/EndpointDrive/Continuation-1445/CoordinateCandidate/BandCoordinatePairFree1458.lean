import BandCoordinatePairData1458
namespace RectangularH3.BandCoordinate1458
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem fin_id : ∀ (f g : Fin 34), nn (columnEquiv (.inr f)) g = if f=g then 1 else 0 := by
  decide +kernel
#print axioms fin_id
end RectangularH3.BandCoordinate1458
