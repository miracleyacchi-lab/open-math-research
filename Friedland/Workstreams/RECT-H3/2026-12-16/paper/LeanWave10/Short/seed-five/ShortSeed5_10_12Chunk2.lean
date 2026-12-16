import ShortSeed5_10_12Base
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q5_10_12_p8 : checkPartsRow Q5_10_12_red 5 10 24 8 = true := by rfl
theorem Q5_10_12_r8 : checkReducedRow Q5_10_12_red 5 10 12 24 8 = true := by rfl
theorem Q5_10_12_p9 : checkPartsRow Q5_10_12_red 5 10 24 9 = true := by rfl
theorem Q5_10_12_r9 : checkReducedRow Q5_10_12_red 5 10 12 24 9 = true := by rfl
theorem Q5_10_12_p10 : checkPartsRow Q5_10_12_red 5 10 24 10 = true := by rfl
theorem Q5_10_12_r10 : checkReducedRow Q5_10_12_red 5 10 12 24 10 = true := by rfl
theorem Q5_10_12_p11 : checkPartsRow Q5_10_12_red 5 10 24 11 = true := by rfl
theorem Q5_10_12_r11 : checkReducedRow Q5_10_12_red 5 10 12 24 11 = true := by rfl
end RectangularH3.QuotientBinary
