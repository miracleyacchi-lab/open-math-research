import ShortSeed5_10_12Base
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q5_10_12_p24 : checkPartsRow Q5_10_12_red 5 10 24 24 = true := by rfl
theorem Q5_10_12_r24 : checkReducedRow Q5_10_12_red 5 10 12 24 24 = true := by rfl
theorem Q5_10_12_p25 : checkPartsRow Q5_10_12_red 5 10 24 25 = true := by rfl
theorem Q5_10_12_r25 : checkReducedRow Q5_10_12_red 5 10 12 24 25 = true := by rfl
end RectangularH3.QuotientBinary
