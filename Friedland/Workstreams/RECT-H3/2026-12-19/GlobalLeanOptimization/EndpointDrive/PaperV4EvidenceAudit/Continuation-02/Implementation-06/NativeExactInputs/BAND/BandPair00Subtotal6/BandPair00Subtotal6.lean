import BandPair00Subtotals
namespace RectangularH3.LowDeficit.BAND
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem pair00subtotal6 : pair00sub 6 = pair00totals.getD 6 0 := by
  decide +kernel
end RectangularH3.LowDeficit.BAND
