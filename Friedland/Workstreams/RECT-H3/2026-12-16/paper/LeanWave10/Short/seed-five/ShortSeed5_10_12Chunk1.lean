import ShortSeed5_10_12Base
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q5_10_12_p4 : checkPartsRow Q5_10_12_red 5 10 24 4 = true := by rfl
theorem Q5_10_12_r4 : checkReducedRow Q5_10_12_red 5 10 12 24 4 = true := by rfl
theorem Q5_10_12_p5 : checkPartsRow Q5_10_12_red 5 10 24 5 = true := by rfl
theorem Q5_10_12_r5 : checkReducedRow Q5_10_12_red 5 10 12 24 5 = true := by rfl
theorem Q5_10_12_p6 : checkPartsRow Q5_10_12_red 5 10 24 6 = true := by rfl
theorem Q5_10_12_r6 : checkReducedRow Q5_10_12_red 5 10 12 24 6 = true := by rfl
theorem Q5_10_12_p7 : checkPartsRow Q5_10_12_red 5 10 24 7 = true := by rfl
theorem Q5_10_12_r7 : checkReducedRow Q5_10_12_red 5 10 12 24 7 = true := by rfl
end RectangularH3.QuotientBinary
