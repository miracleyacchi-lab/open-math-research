import ShortSeed5_10_12Base
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q5_10_12_p16 : checkPartsRow Q5_10_12_red 5 10 24 16 = true := by rfl
theorem Q5_10_12_r16 : checkReducedRow Q5_10_12_red 5 10 12 24 16 = true := by rfl
theorem Q5_10_12_p17 : checkPartsRow Q5_10_12_red 5 10 24 17 = true := by rfl
theorem Q5_10_12_r17 : checkReducedRow Q5_10_12_red 5 10 12 24 17 = true := by rfl
theorem Q5_10_12_p18 : checkPartsRow Q5_10_12_red 5 10 24 18 = true := by rfl
theorem Q5_10_12_r18 : checkReducedRow Q5_10_12_red 5 10 12 24 18 = true := by rfl
theorem Q5_10_12_p19 : checkPartsRow Q5_10_12_red 5 10 24 19 = true := by rfl
theorem Q5_10_12_r19 : checkReducedRow Q5_10_12_red 5 10 12 24 19 = true := by rfl
end RectangularH3.QuotientBinary
