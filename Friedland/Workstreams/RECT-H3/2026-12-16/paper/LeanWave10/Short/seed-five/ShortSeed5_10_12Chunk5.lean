import ShortSeed5_10_12Base
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q5_10_12_p20 : checkPartsRow Q5_10_12_red 5 10 24 20 = true := by rfl
theorem Q5_10_12_r20 : checkReducedRow Q5_10_12_red 5 10 12 24 20 = true := by rfl
theorem Q5_10_12_p21 : checkPartsRow Q5_10_12_red 5 10 24 21 = true := by rfl
theorem Q5_10_12_r21 : checkReducedRow Q5_10_12_red 5 10 12 24 21 = true := by rfl
theorem Q5_10_12_p22 : checkPartsRow Q5_10_12_red 5 10 24 22 = true := by rfl
theorem Q5_10_12_r22 : checkReducedRow Q5_10_12_red 5 10 12 24 22 = true := by rfl
theorem Q5_10_12_p23 : checkPartsRow Q5_10_12_red 5 10 24 23 = true := by rfl
theorem Q5_10_12_r23 : checkReducedRow Q5_10_12_red 5 10 12 24 23 = true := by rfl
end RectangularH3.QuotientBinary
