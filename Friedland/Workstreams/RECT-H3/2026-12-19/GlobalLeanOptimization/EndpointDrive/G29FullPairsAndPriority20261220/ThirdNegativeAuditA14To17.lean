import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows14To17 : ([14, 15, 16, 17] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows14To17
end RectangularH3.ThirdNegativeArithmetic
