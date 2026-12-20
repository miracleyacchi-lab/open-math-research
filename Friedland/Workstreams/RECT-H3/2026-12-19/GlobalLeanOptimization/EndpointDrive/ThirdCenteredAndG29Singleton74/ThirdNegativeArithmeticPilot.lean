import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem negative_row_9 : rowMatches 9 = true := by decide +kernel
theorem negative_row_24 : rowMatches 24 = true := by decide +kernel
theorem negative_row_115 : rowMatches 115 = true := by decide +kernel

#print axioms negative_row_9
#print axioms negative_row_24
#print axioms negative_row_115
end RectangularH3.ThirdNegativeArithmetic
