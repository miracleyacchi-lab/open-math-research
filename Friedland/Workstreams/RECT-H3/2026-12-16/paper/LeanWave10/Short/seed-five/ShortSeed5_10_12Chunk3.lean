import ShortSeed5_10_12Base
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q5_10_12_p12 : checkPartsRow Q5_10_12_red 5 10 24 12 = true := by rfl
theorem Q5_10_12_r12 : checkReducedRow Q5_10_12_red 5 10 12 24 12 = true := by rfl
theorem Q5_10_12_p13 : checkPartsRow Q5_10_12_red 5 10 24 13 = true := by rfl
theorem Q5_10_12_r13 : checkReducedRow Q5_10_12_red 5 10 12 24 13 = true := by rfl
theorem Q5_10_12_p14 : checkPartsRow Q5_10_12_red 5 10 24 14 = true := by rfl
theorem Q5_10_12_r14 : checkReducedRow Q5_10_12_red 5 10 12 24 14 = true := by rfl
theorem Q5_10_12_p15 : checkPartsRow Q5_10_12_red 5 10 24 15 = true := by rfl
theorem Q5_10_12_r15 : checkReducedRow Q5_10_12_red 5 10 12 24 15 = true := by rfl
end RectangularH3.QuotientBinary
