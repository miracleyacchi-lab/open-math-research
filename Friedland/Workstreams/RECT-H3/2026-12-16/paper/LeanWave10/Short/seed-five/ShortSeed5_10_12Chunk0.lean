import ShortSeed5_10_12Base
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q5_10_12_p0 : checkPartsRow Q5_10_12_red 5 10 24 0 = true := by rfl
theorem Q5_10_12_r0 : checkReducedRow Q5_10_12_red 5 10 12 24 0 = true := by rfl
theorem Q5_10_12_p1 : checkPartsRow Q5_10_12_red 5 10 24 1 = true := by rfl
theorem Q5_10_12_r1 : checkReducedRow Q5_10_12_red 5 10 12 24 1 = true := by rfl
theorem Q5_10_12_p2 : checkPartsRow Q5_10_12_red 5 10 24 2 = true := by rfl
theorem Q5_10_12_r2 : checkReducedRow Q5_10_12_red 5 10 12 24 2 = true := by rfl
theorem Q5_10_12_p3 : checkPartsRow Q5_10_12_red 5 10 24 3 = true := by rfl
theorem Q5_10_12_r3 : checkReducedRow Q5_10_12_red 5 10 12 24 3 = true := by rfl
end RectangularH3.QuotientBinary
