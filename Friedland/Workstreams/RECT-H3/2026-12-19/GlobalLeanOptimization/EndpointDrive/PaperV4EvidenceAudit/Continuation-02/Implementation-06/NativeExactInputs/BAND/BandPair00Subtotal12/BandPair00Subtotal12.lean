import BandPair00Subtotals
namespace RectangularH3.LowDeficit.BAND
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem pair00subtotal12 : pair00sub 12 = pair00totals.getD 12 0 := by
  decide +kernel
end RectangularH3.LowDeficit.BAND
